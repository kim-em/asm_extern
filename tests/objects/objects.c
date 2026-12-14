/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
*/

/*
The runtime-to-model fixture for borrowed `ByteArray`s, `FloatArray`s and `String`s
(`docs/objects.md` §7), linked by `run.sh` with the object-checked aggregates of `FNV1a` and
`AsmExternalTests.Objects` and with Lean's runtime.

1. For objects allocated by the runtime (`lean_alloc_sarray`) with sizes on both sides of
   mimalloc's small-size limit `MI_SMALL_SIZE_MAX` and of `LEAN_MAX_SMALL_OBJECT_SIZE`, so through
   each of the runtime's allocation paths, the bytes in memory are those of the model
   `leanByteArray p bs` or `leanFloatArray p xs`: a nonzero 8-aligned `p`, `m_size` as eight
   little-endian bytes at `p + 8` and the data at `p + 24` (for a `FloatArray`, the bit pattern
   of each element as eight little-endian bytes); and `fnv1a`, `sizeSum` (with an aliased pair)
   and `xorBits` agree with reference implementations in C.
2. Strings from the runtime's constructors and string operations, checked against the model
   `leanString p s` from the bytes alone: well-formed UTF-8, `m_size` one more than their number,
   `m_length` their number of code points; and `byteSize`, `length64` and `leadBytes` against
   those counts. Two objects that break Lean's string invariant (made with the unchecked
   constructors) are rejected by the check.
3. Objects placed by hand in a read-only mapping, against inaccessible pages: the data ending
   at most 7 bytes (for a multiple of 8, exactly) before an inaccessible page, and the header
   (`m_rc` and the rest of the first eight bytes) on an inaccessible page. A routine that reads only the
   footprint runs there.

The compacted form (objects in an `.olean`-style region) is covered from Lean, by
`examples/FNV1a/FNV1aDemo.lean` for `ByteArray` and by `tests/AsmExternalTests/Main.lean` for
`FloatArray` and `String`.
*/

#define _DEFAULT_SOURCE /* MAP_ANONYMOUS */
#include <lean/lean.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <signal.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

/* As in the `main` that Lean's C backend writes. */
void lean_initialize_runtime_module(void);

uint64_t asm_extern_ByteArray_fnv1a(lean_object*);
uint64_t asm_extern_AsmExternalTests_Objects_sizeSum(lean_object*, lean_object*);
uint64_t asm_extern_AsmExternalTests_Objects_xorBits(lean_object*);
uint64_t asm_extern_AsmExternalTests_Objects_byteSize(lean_object*);
uint64_t asm_extern_AsmExternalTests_Objects_length64(lean_object*);
uint64_t asm_extern_AsmExternalTests_Objects_leadBytes(lean_object*);

static int failures = 0;

static void check(int ok, const char *what) {
  printf("%s %s\n", ok ? "ok  " : "FAIL", what);
  if (!ok) failures++;
}

/* Whether reading the byte at `a` kills the process with `SIGSEGV` (in a child). */
static int faults(const volatile unsigned char *a) {
  pid_t pid = fork();
  if (pid == 0) {
    struct rlimit none = {0, 0};
    setrlimit(RLIMIT_CORE, &none); /* no core dump */
    signal(SIGSEGV, SIG_DFL);      /* the runtime's handler (stack overflow) is not for this */
    (void)*a;
    _exit(0);
  }
  int status;
  if (pid < 0 || waitpid(pid, &status, 0) != pid) return 0;
  return WIFSIGNALED(status) && WTERMSIG(status) == SIGSEGV;
}

static uint64_t fnv1a_ref(const uint8_t *p, size_t n) {
  uint64_t h = 0xcbf29ce484222325ull;
  for (size_t i = 0; i < n; i++) {
    h ^= p[i];
    h *= 0x100000001b3ull;
  }
  return h;
}

static uint64_t next(uint64_t x) {
  x ^= x << 13;
  x ^= x >> 7;
  x ^= x << 17;
  return x;
}

/* The word stored for element `i` of a `FloatArray`: pseudo-random, and every seventh a NaN with
   a random sign and payload. */
static uint64_t float_word(uint64_t x, size_t i) {
  return i % 7 == 3 ? x | 0x7ff0000000000001ull : x;
}

/* `xorBits_prototype`: Lean's `Float.toBits` is the canonical NaN `0x7ff8000000000000` for every
   NaN encoding (`docs/floats.md` §3). */
static uint64_t xor_ref(const uint64_t *bits, size_t n) {
  uint64_t h = 0;
  for (size_t i = 0; i < n; i++)
    h ^= (bits[i] & 0x7fffffffffffffffull) > 0x7ff0000000000000ull ? 0x7ff8000000000000ull : bits[i];
  return h;
}

/* The model, read back from the bytes at `p`: `leanByteArray p bs` (`elem == 1`, with `n` bytes
   `bs`) or `leanFloatArray p xs` (`elem == 8`, with `n` elements stored as the words `bits`, so
   `xs[i] = Float.ofBits bits[i]`): a nonzero 8-aligned `p`, `n` as eight little-endian bytes at
   `p + 8`, and from `p + 24` the bytes, or each word as eight little-endian bytes. */
static int matches_model(const unsigned char *p, size_t elem, const uint8_t *bs,
                         const uint64_t *bits, size_t n) {
  uint64_t size = 0;
  for (int i = 0; i < 8; i++) size |= (uint64_t)p[8 + i] << (8 * i);
  if (p == NULL || (uintptr_t)p % 8 != 0 || (uintptr_t)p + 24 + elem * n < (uintptr_t)p ||
      size != n)
    return 0;
  if (elem == 1) return memcmp(p + 24, bs, n) == 0;
  for (size_t i = 0; i < n; i++)
    for (int j = 0; j < 8; j++)
      if (p[24 + 8 * i + j] != (uint8_t)(bits[i] >> (8 * j))) return 0;
  return 1;
}

/* The routines on the object at `p`, against the references in C. */
static void run_routines(const unsigned char *p, size_t elem, const uint8_t *bs,
                         const uint64_t *bits, size_t n, const char *where) {
  char what[200];
  lean_object *o = (lean_object *)p;
  if (elem == 1) {
    snprintf(what, sizeof what, "%zu-byte array %s: fnv1a", n, where);
    check(asm_extern_ByteArray_fnv1a(o) == fnv1a_ref(bs, n), what);
    snprintf(what, sizeof what, "%zu-byte array %s: sizeSum of an aliased pair", n, where);
    check(asm_extern_AsmExternalTests_Objects_sizeSum(o, o) == 2 * (uint64_t)n, what);
  } else {
    snprintf(what, sizeof what, "%zu-element FloatArray %s: xorBits", n, where);
    check(asm_extern_AsmExternalTests_Objects_xorBits(o) == xor_ref(bits, n), what);
  }
}

/* An object allocated by the runtime (`lean_alloc_sarray`) with `n` elements of `elem` bytes,
   filled through the runtime's accessors. */
static void runtime_object(size_t n, size_t elem) {
  lean_object *o = lean_alloc_sarray(elem, n, n);
  uint8_t *data = lean_sarray_cptr(o);
  uint64_t *bits = elem == 8 ? malloc(8 * n + 8) : NULL;
  uint64_t x = n + elem;
  for (size_t i = 0; i < n; i++) {
    x = next(x);
    if (elem == 1) {
      data[i] = (uint8_t)x;
    } else {
      bits[i] = float_word(x, i);
      double d;
      memcpy(&d, &bits[i], 8);
      lean_float_array_cptr(o)[i] = d;
    }
  }
  char what[200], where[80];
  snprintf(where, sizeof where, "(%zu-byte object)", 24 + elem * n);
  snprintf(what, sizeof what, "%zu-%s %s: memory is %s", n,
           elem == 1 ? "byte array" : "element FloatArray", where,
           elem == 1 ? "leanByteArray" : "leanFloatArray");
  check(matches_model((const unsigned char *)o, elem, data, bits, n), what);
  run_routines((const unsigned char *)o, elem, data, bits, n, where);
  free(bits);
  lean_dec(o);
}

/* Builds the footprint of an array of `n` elements of `elem` bytes in a fresh mapping, made
   read-only, so that the data ends at the end of a page followed by an inaccessible page, or
   (`header_guarded`) so that the first eight bytes of the object lie on an inaccessible page. */
static void mapped_object(size_t n, size_t elem, int header_guarded) {
  long page = sysconf(_SC_PAGESIZE);
  size_t len = elem * n;
  size_t span = ((24 + len + page - 1) / page + 2) * page;
  unsigned char *base = mmap(NULL, span, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS,
                             -1, 0);
  if (base == MAP_FAILED) {
    check(0, "mmap");
    return;
  }
  unsigned char *p;
  if (header_guarded)
    p = base + page - 8; /* bytes [p, p + 8) on page 0, which is made inaccessible */
  else
    p = base + span - page - 24 - len; /* data ends where the last page, inaccessible, begins */
  if ((uintptr_t)p % 8 != 0) p -= (uintptr_t)p % 8; /* only when !header_guarded */
  for (int i = 0; i < 8; i++) p[8 + i] = (uint8_t)((uint64_t)n >> (8 * i));
  memset(p + 16, 0xAB, 8); /* m_capacity: not read */
  uint64_t *bits = elem == 8 ? malloc(8 * n + 8) : NULL;
  uint64_t x = n + 99;
  for (size_t i = 0; i < n; i++) {
    x = next(x);
    if (elem == 1) {
      p[24 + i] = (uint8_t)x;
    } else {
      bits[i] = float_word(x, i);
      for (int j = 0; j < 8; j++) p[24 + 8 * i + j] = (uint8_t)(bits[i] >> (8 * j));
    }
  }
  if (!header_guarded) memset(p, 0xCD, 8);
  mprotect(base, span, PROT_READ);
  if (header_guarded)
    mprotect(base, page, PROT_NONE);
  else
    mprotect(base + span - page, page, PROT_NONE);
  char what[200], where[80];
  snprintf(where, sizeof where, "in a read-only mapping, %s",
           header_guarded ? "header on an inaccessible page" : "data against an inaccessible page");
  snprintf(what, sizeof what, "%zu-%s %s: the page faults", n,
           elem == 1 ? "byte array" : "element FloatArray", where);
  check(faults(header_guarded ? p : base + span - page), what);
  run_routines(p, elem, p + 24, bits, n, where);
  free(bits);
  munmap(base, span);
}

/* ---- Strings ---- */

/* Whether `b[0 .. n)` is well-formed UTF-8 (no overlong forms, no surrogates, nothing above
   U+10FFFF), as `ByteArray.IsValidUTF8` requires; `*cps` is then the number of code points. */
static int valid_utf8(const uint8_t *b, size_t n, size_t *cps) {
  size_t i = 0, k = 0;
  while (i < n) {
    uint8_t c = b[i];
    size_t len;
    uint32_t cp;
    if (c < 0x80) { len = 1; cp = c; }
    else if (c >= 0xc2 && c < 0xe0) { len = 2; cp = c & 0x1f; }
    else if (c >= 0xe0 && c < 0xf0) { len = 3; cp = c & 0x0f; }
    else if (c >= 0xf0 && c < 0xf5) { len = 4; cp = c & 0x07; }
    else return 0;
    if (i + len > n) return 0;
    for (size_t j = 1; j < len; j++) {
      if ((b[i + j] & 0xc0) != 0x80) return 0;
      cp = (cp << 6) | (b[i + j] & 0x3f);
    }
    if ((len == 3 && cp < 0x800) || (len == 4 && (cp < 0x10000 || cp > 0x10ffff)) ||
        (cp >= 0xd800 && cp <= 0xdfff))
      return 0;
    i += len;
    k++;
  }
  *cps = k;
  return 1;
}

/* The model `leanString p s`, read back from the bytes at `p`: a nonzero 8-aligned `p`; `m_size`
   at `p + 8`, eight little-endian bytes, at least 1; the `m_size - 1` bytes at `p + 32` valid
   UTF-8 (they are then `s.toByteArray` of exactly one `s`); and `m_length` at `p + 24` the number
   of their code points (`s.length`). If `bytes` is given, the bytes are `bytes[0 .. n)`. */
static int matches_string(const unsigned char *p, const uint8_t *bytes, size_t n) {
  uint64_t size = 0, length = 0;
  for (int i = 0; i < 8; i++) size |= (uint64_t)p[8 + i] << (8 * i);
  for (int i = 0; i < 8; i++) length |= (uint64_t)p[24 + i] << (8 * i);
  size_t cps;
  if (p == NULL || (uintptr_t)p % 8 != 0 || size < 1) return 0;
  if (bytes != NULL && (size != n + 1 || memcmp(p + 32, bytes, n) != 0)) return 0;
  return valid_utf8(p + 32, size - 1, &cps) && cps == length;
}

/* The model check, and the three routines against it: `byteSize` is `m_size - 1`, and both
   `length64` (which reads `m_length`) and `leadBytes` (which counts the bytes that do not start
   with `10`) are the number of code points, counted here from the bytes. */
static void check_string(const unsigned char *p, const uint8_t *bytes, size_t n,
                         const char *where) {
  char what[200];
  snprintf(what, sizeof what, "string %s: memory is leanString", where);
  int ok = matches_string(p, bytes, n);
  check(ok, what);
  if (!ok) return;
  size_t size = 0, cps;
  for (int i = 0; i < 8; i++) size |= (size_t)p[8 + i] << (8 * i);
  valid_utf8(p + 32, size - 1, &cps);
  lean_object *o = (lean_object *)p;
  snprintf(what, sizeof what, "string %s: byteSize", where);
  check(asm_extern_AsmExternalTests_Objects_byteSize(o) == size - 1, what);
  snprintf(what, sizeof what, "string %s: length64", where);
  check(asm_extern_AsmExternalTests_Objects_length64(o) == cps, what);
  snprintf(what, sizeof what, "string %s: leadBytes", where);
  check(asm_extern_AsmExternalTests_Objects_leadBytes(o) == cps, what);
}

/* Appends to `buf` the UTF-8 encoding of a pseudo-random code point of 1 to 4 bytes (no
   surrogates), and returns its length. */
static size_t random_char(uint64_t *x, uint8_t *buf) {
  *x = next(*x);
  uint32_t r = (uint32_t)(*x >> 11);
  switch (*x % 4) {
  case 0:
    buf[0] = (uint8_t)(r % 0x80);
    return 1;
  case 1: {
    uint32_t c = 0x80 + r % (0x800 - 0x80);
    buf[0] = (uint8_t)(0xc0 | (c >> 6));
    buf[1] = (uint8_t)(0x80 | (c & 0x3f));
    return 2;
  }
  case 2: {
    uint32_t c = 0x800 + r % (0x10000 - 0x800 - 0x800);
    if (c >= 0xd800) c += 0x800; /* skip the surrogates */
    buf[0] = (uint8_t)(0xe0 | (c >> 12));
    buf[1] = (uint8_t)(0x80 | ((c >> 6) & 0x3f));
    buf[2] = (uint8_t)(0x80 | (c & 0x3f));
    return 3;
  }
  default: {
    uint32_t c = 0x10000 + r % (0x110000 - 0x10000);
    buf[0] = (uint8_t)(0xf0 | (c >> 18));
    buf[1] = (uint8_t)(0x80 | ((c >> 12) & 0x3f));
    buf[2] = (uint8_t)(0x80 | ((c >> 6) & 0x3f));
    buf[3] = (uint8_t)(0x80 | (c & 0x3f));
    return 4;
  }
  }
}

/* At most `n` bytes of pseudo-random UTF-8 into `buf` (no NUL), and the number of bytes. */
static size_t random_utf8(uint64_t x, uint8_t *buf, size_t n) {
  size_t k = 0;
  uint8_t c[4];
  for (;;) {
    size_t l = random_char(&x, c);
    if (k + l > n) break;
    if (l == 1 && c[0] == 0) c[0] = 'a';
    memcpy(buf + k, c, l);
    k += l;
  }
  while (k < n) buf[k++] = 'z'; /* fill to exactly `n` with ASCII */
  return k;
}

/* Strings from the runtime: built from bytes (validated), by `lean_string_push` (in place and
   reallocating), `lean_string_append` and `lean_string_utf8_extract`, at byte sizes on both sides
   of the allocators' limits. */
static void runtime_strings(void) {
  size_t sizes[] = {0, 1, 2, 3, 4, 5, 31, 100, MI_SMALL_SIZE_MAX - 33, MI_SMALL_SIZE_MAX - 32,
                    LEAN_MAX_SMALL_OBJECT_SIZE - 33, LEAN_MAX_SMALL_OBJECT_SIZE - 32, 65536,
                    1000000};
  char where[120];
  for (size_t i = 0; i < sizeof sizes / sizeof sizes[0]; i++) {
    size_t n = sizes[i];
    uint8_t *buf = malloc(n + 1);
    random_utf8(n + 5, buf, n);
    lean_object *o = lean_mk_string_from_bytes((const char *)buf, n);
    snprintf(where, sizeof where, "of %zu bytes (lean_mk_string_from_bytes)", n);
    check_string((const unsigned char *)o, buf, n, where);
    lean_dec(o);
    buf[n] = 0;
    o = lean_mk_string((const char *)buf);
    snprintf(where, sizeof where, "of %zu bytes (lean_mk_string)", n);
    check_string((const unsigned char *)o, buf, n, where);
    lean_dec(o);
    free(buf);
  }
  /* Invalid input is replaced (by U+FFFD), so the result is again a model string. */
  const char *invalid[] = {"\xff", "a\xc0\x80" "b", "\xed\xa0\x80", "\xf4\x90\x80\x80", "\xe2\x82"};
  for (size_t i = 0; i < sizeof invalid / sizeof invalid[0]; i++) {
    lean_object *o = lean_mk_string_from_bytes(invalid[i], strlen(invalid[i]));
    snprintf(where, sizeof where, "from invalid input %zu (lean_mk_string_from_bytes)", i);
    check_string((const unsigned char *)o, NULL, 0, where);
    lean_dec(o);
  }
  /* A NUL inside the string is a character like any other. */
  lean_object *z = lean_mk_string_from_bytes("a\0b\0", 4);
  check_string((const unsigned char *)z, (const uint8_t *)"a\0b\0", 4, "with NULs inside");
  lean_dec(z);
  /* Pushing characters one at a time: in place while the capacity lasts, then reallocated. */
  lean_object *s = lean_mk_string("");
  uint64_t x = 77;
  for (int k = 0; k < 3000; k++) {
    x = next(x);
    uint32_t c = (uint32_t)(x % 0x110000);
    if (c >= 0xd800 && c <= 0xdfff) c = 0x41;
    s = lean_string_push(s, c);
    if (k % 97 == 0 || k == 2999) {
      snprintf(where, sizeof where, "after %d pushes", k + 1);
      check_string((const unsigned char *)s, NULL, 0, where);
    }
  }
  /* A shared string, appended to (copied), and an extract of a part of it. */
  lean_inc(s);
  lean_object *t = lean_string_append(s, s);
  check_string((const unsigned char *)t, NULL, 0, "appended to itself");
  lean_object *e = lean_string_utf8_extract(t, lean_box(5), lean_box(lean_string_size(t) / 2));
  check_string((const unsigned char *)e, NULL, 0, "extracted");
  lean_dec(e);
  lean_dec(t);
  lean_dec(s);
  /* A negative control: an object built with an unchecked constructor from invalid bytes is no
     `String` (it breaks Lean's invariant), and the model check rejects it. */
  lean_object *bad = lean_mk_string_from_bytes_unchecked("\xff", 1);
  check(!matches_string((const unsigned char *)bad, NULL, 0),
        "the model check rejects an object holding invalid UTF-8");
  lean_dec(bad);
  /* And one whose `m_length` is wrong. */
  lean_object *badlen = lean_mk_string_unchecked("abc", 3, 2);
  check(!matches_string((const unsigned char *)badlen, NULL, 0),
        "the model check rejects an object whose m_length is not its number of characters");
  lean_dec(badlen);
}

/* The footprint of an `n`-byte string in a fresh read-only mapping, with no NUL after the bytes:
   the bytes end where an inaccessible page begins (exactly, when `n` is a multiple of 8), or
   (`header_guarded`) the first eight bytes of the object are on an inaccessible page. */
static void mapped_string(size_t n, int header_guarded) {
  long page = sysconf(_SC_PAGESIZE);
  size_t span = ((32 + n + page - 1) / page + 2) * page;
  unsigned char *base = mmap(NULL, span, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS,
                             -1, 0);
  if (base == MAP_FAILED) {
    check(0, "mmap");
    return;
  }
  unsigned char *p = header_guarded ? base + page - 8 : base + span - page - 32 - n;
  if ((uintptr_t)p % 8 != 0) p -= (uintptr_t)p % 8;
  random_utf8(n + 11, p + 32, n);
  size_t cps;
  valid_utf8(p + 32, n, &cps);
  for (int i = 0; i < 8; i++) p[8 + i] = (uint8_t)((uint64_t)(n + 1) >> (8 * i));
  memset(p + 16, 0xAB, 8); /* m_capacity: not read */
  for (int i = 0; i < 8; i++) p[24 + i] = (uint8_t)((uint64_t)cps >> (8 * i));
  if (!header_guarded) memset(p, 0xCD, 8);
  mprotect(base, span, PROT_READ);
  if (header_guarded)
    mprotect(base, page, PROT_NONE);
  else
    mprotect(base + span - page, page, PROT_NONE);
  char what[200], where[120];
  snprintf(where, sizeof where, "of %zu bytes in a read-only mapping, %s", n,
           header_guarded ? "header on an inaccessible page" : "bytes against an inaccessible page");
  snprintf(what, sizeof what, "string %s: the page faults", where);
  check(faults(header_guarded ? p : base + span - page), what);
  check_string(p, NULL, 0, where);
  munmap(base, span);
}

int main(void) {
  setvbuf(stdout, NULL, _IONBF, 0);
  lean_initialize_runtime_module();
  size_t sizes[] = {0, 1, 7, 8, 100, MI_SMALL_SIZE_MAX - 24, MI_SMALL_SIZE_MAX - 23,
                    LEAN_MAX_SMALL_OBJECT_SIZE - 24, LEAN_MAX_SMALL_OBJECT_SIZE - 23, 65536,
                    1000000};
  for (size_t i = 0; i < sizeof sizes / sizeof sizes[0]; i++) runtime_object(sizes[i], 1);
  /* The same object sizes (rounded down to a whole element) for `FloatArray`s. */
  size_t floats[] = {0, 1, 2, 13, (MI_SMALL_SIZE_MAX - 24) / 8, (MI_SMALL_SIZE_MAX - 24) / 8 + 1,
                     (LEAN_MAX_SMALL_OBJECT_SIZE - 24) / 8,
                     (LEAN_MAX_SMALL_OBJECT_SIZE - 24) / 8 + 1, 8192, 125000};
  for (size_t i = 0; i < sizeof floats / sizeof floats[0]; i++) runtime_object(floats[i], 8);
  size_t mapped[] = {0, 1, 13, 4096, 10000};
  for (size_t i = 0; i < sizeof mapped / sizeof mapped[0]; i++) {
    for (int g = 0; g < 2; g++) {
      mapped_object(mapped[i], 1, g);
      mapped_object(mapped[i], 8, g);
    }
  }
  runtime_strings();
  size_t smapped[] = {0, 1, 8, 13, 4096, 10000};
  for (size_t i = 0; i < sizeof smapped / sizeof smapped[0]; i++) {
    mapped_string(smapped[i], 0);
    mapped_string(smapped[i], 1);
  }
  if (failures == 0) {
    printf("all checks passed\n");
    return 0;
  }
  printf("%d checks failed\n", failures);
  return 1;
}
