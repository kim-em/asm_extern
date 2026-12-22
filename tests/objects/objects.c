/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
*/

/*
The runtime-to-model fixture for borrowed `ByteArray`s, `FloatArray`s, `String`s and arrays of
scalars, linked by `run.sh` with the object-checked aggregates of `FNV1a`,
`AsmExternTests.Objects` and `AsmExternTests.Arrays` and with Lean's runtime.

1. For objects allocated by the runtime (`lean_alloc_sarray`) with sizes on both sides of
   mimalloc's small-size limit `MI_SMALL_SIZE_MAX` and of `LEAN_MAX_SMALL_OBJECT_SIZE`, so through
   each of the runtime's allocation paths, the bytes in memory are those of the model
   `ByteArray.At p x` or `FloatArray.At p x` (`lean_object_model`'s `p ⇝[.x86_64_4level; memReader m] x`:
   `IsByteArray` or `IsFloatArray`, in a heap that the memory is a view of, `EncodesView`): a
   nonzero 8-aligned `p`, `m_size` as eight little-endian bytes at `p + 8` and the data at
   `p + 24` (for a `FloatArray`, the bit pattern of each element as eight little-endian bytes),
   all below `2 ^ 47` (the address profile `x86_64_4level`); and `fnv1a`, `sizeSum` (with an aliased pair),
   `byteAt` (at each index and past the end) and `xorBits` agree with reference implementations
   in C.
2. Strings from the runtime's constructors and string operations, checked against the model
   (`IsString`) from the bytes alone: well-formed UTF-8, `m_size` one more than their number,
   `m_length` their number of code points; and `byteSize`, `length64` and `leadBytes` against
   those counts. Two objects that break Lean's string invariant (made with the unchecked
   constructors) are rejected by the check.
3. Objects placed by hand in a read-only mapping, against inaccessible pages: the data ending
   at most 7 bytes (for a multiple of 8, exactly) before an inaccessible page, and the header
   (`m_rc` and the rest of the first eight bytes) on an inaccessible page. A routine that reads only the
   footprint runs there.
4. Arrays of `UInt8`, `UInt32`, `UInt64` and `Float` from the runtime (`lean_alloc_array`, and
   `lean_array_push` from an empty array, which reallocates), with elements boxed as Lean's
   compiler boxes them (`lean_box`, `lean_box_uint32`, `lean_box_uint64`, `lean_box_float`) and
   some boxes shared between elements, at sizes on both sides of the allocators' limits, checked
   against the model (`IsArray`) from the bytes alone, and `sumU8`, `sumU32`, `sumU64` and
   `xorF` against references in C. Two negative controls: a scalar box where a `UInt64` box
   belongs, and a pointer where a `UInt8` scalar belongs, are rejected by the check. Arrays and
   boxes placed by hand in a read-only mapping, with the header of the array or of a box on an
   inaccessible page, or the element words against one.

5. The count that the guard of an in-place routine reads (claim C12 of the in-place design):
   `m_rc` is the 32-bit field at offset 0 (a `static_assert`), and for a fresh object (count 1),
   after `lean_inc` (2), after `lean_mark_persistent` (0, the count of a compacted object too),
   after `lean_mark_mt` (negative) and after an increment that overflows into the sticky range,
   the guard's `cmpl $1, (%rdi)` followed by `jne` (run here as inline assembly) takes the fast
   path exactly when `lean_is_exclusive` holds. Three variants of the guard disagree with
   `lean_is_exclusive` on one of the states, so this check kills them: `jge` in place of `jne`
   (passes the count 2), `jle` (passes 0 and the negative counts) and a 64-bit `cmpq`, which
   reads `m_cs_sz`, `m_other` and `m_tag` with the count and fails on the fresh object.

The compacted form (objects in an `.olean`-style region) is covered from Lean, by
`examples/FNV1a/FNV1aDemo.lean` for `ByteArray` and by `tests/AsmExternTests/Main.lean` for
`FloatArray`, `String` and the arrays of scalars.
*/

#define _DEFAULT_SOURCE /* MAP_ANONYMOUS */
#include <lean/lean.h>
#include <assert.h>
#include <limits.h>
#include <stddef.h>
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
uint64_t asm_extern_AsmExternTests_Objects_sizeSum(lean_object*, lean_object*);
uint8_t asm_extern_AsmExternTests_Objects_byteAt(lean_object*, uint64_t);
uint64_t asm_extern_AsmExternTests_Objects_xorBits(lean_object*);
uint64_t asm_extern_AsmExternTests_Objects_byteSize(lean_object*);
uint64_t asm_extern_AsmExternTests_Objects_length64(lean_object*);
uint64_t asm_extern_AsmExternTests_Objects_leadBytes(lean_object*);
uint64_t asm_extern_AsmExternTests_Arrays_sumU8(lean_object*);
uint64_t asm_extern_AsmExternTests_Arrays_sumU32(lean_object*);
uint64_t asm_extern_AsmExternTests_Arrays_sumU64(lean_object*);
uint64_t asm_extern_AsmExternTests_Arrays_xorF(lean_object*);

static int failures = 0;

/* The top of the address profile of the object facts (`AddrProfile.x86_64_4level`): every byte
   of an object's footprint is below it. */
#define PROFILE_TOP ((uint64_t)1 << 47)

/* The `n` bytes from `a` are below `PROFILE_TOP` (`AddrProfile.RangeOK`). */
static int range_ok(uint64_t a, uint64_t n) {
  return a <= PROFILE_TOP && n <= PROFILE_TOP - a;
}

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

/* `xorBits.prototype`: Lean's `Float.toBits` is the canonical NaN `0x7ff8000000000000` for every
   NaN encoding. */
static uint64_t xor_ref(const uint64_t *bits, size_t n) {
  uint64_t h = 0;
  for (size_t i = 0; i < n; i++)
    h ^= (bits[i] & 0x7fffffffffffffffull) > 0x7ff0000000000000ull ? 0x7ff8000000000000ull : bits[i];
  return h;
}

/* The model, read back from the bytes at `p`: an `IsByteArray` (`elem == 1`, with `n` bytes `bs`)
   or an `IsFloatArray` (`elem == 8`, with `n` elements stored as the words `bits`, so
   `xs[i] = Float.ofBits bits[i]`) whose footprint the memory holds: a nonzero 8-aligned `p`
   whose `24 + elem * n` bytes are below `2 ^ 47` (`range_ok`), `n` as eight little-endian
   bytes at `p + 8`, and from `p + 24` the bytes, or each word as eight little-endian bytes. Some
   heap then holds the object at `p` (with capacity `n`, `IsByteArray.ofView`), and the memory is
   a view of it. */
static int matches_model(const unsigned char *p, size_t elem, const uint8_t *bs,
                         const uint64_t *bits, size_t n) {
  uint64_t size = 0;
  for (int i = 0; i < 8; i++) size |= (uint64_t)p[8 + i] << (8 * i);
  if (p == NULL || (uintptr_t)p % 8 != 0 || n > PROFILE_TOP / elem ||
      !range_ok((uintptr_t)p, 24 + elem * n) || size != n)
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
    check(asm_extern_AsmExternTests_Objects_sizeSum(o, o) == 2 * (uint64_t)n, what);
    snprintf(what, sizeof what, "%zu-byte array %s: byteAt at each index and past the end", n,
             where);
    int ok = 1;
    for (size_t i = 0; i < n; i++)
      ok &= asm_extern_AsmExternTests_Objects_byteAt(o, i) == bs[i];
    ok &= asm_extern_AsmExternTests_Objects_byteAt(o, n) == 0;
    ok &= asm_extern_AsmExternTests_Objects_byteAt(o, UINT64_MAX) == 0;
    check(ok, what);
  } else {
    snprintf(what, sizeof what, "%zu-element FloatArray %s: xorBits", n, where);
    check(asm_extern_AsmExternTests_Objects_xorBits(o) == xor_ref(bits, n), what);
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
           elem == 1 ? "a ByteArray" : "a FloatArray");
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

/* The model (`IsString` in a heap that the memory is a view of), read back from the bytes at `p`:
   a nonzero 8-aligned `p`; `m_size` at `p + 8`, eight little-endian bytes, at least 1, with the
   `32 + m_size` bytes from `p` (the bytes and the NUL) below `2 ^ 47` (`range_ok`); the
   `m_size - 1` bytes at `p + 32` valid UTF-8 (they are then `s.toByteArray` of exactly one `s`);
   and `m_length` at `p + 24` the number of their code points (`s.length`). The NUL itself is not
   read. If `bytes` is given, the bytes are `bytes[0 .. n)`. */
static int matches_string(const unsigned char *p, const uint8_t *bytes, size_t n) {
  uint64_t size = 0, length = 0;
  for (int i = 0; i < 8; i++) size |= (uint64_t)p[8 + i] << (8 * i);
  for (int i = 0; i < 8; i++) length |= (uint64_t)p[24 + i] << (8 * i);
  size_t cps;
  if (p == NULL || (uintptr_t)p % 8 != 0 || size < 1 || size > PROFILE_TOP ||
      !range_ok((uintptr_t)p, 32 + size))
    return 0;
  if (bytes != NULL && (size != n + 1 || memcmp(p + 32, bytes, n) != 0)) return 0;
  return valid_utf8(p + 32, size - 1, &cps) && cps == length;
}

/* The model check, and the three routines against it: `byteSize` is `m_size - 1`, and both
   `length64` (which reads `m_length`) and `leadBytes` (which counts the bytes that do not start
   with `10`) are the number of code points, counted here from the bytes. */
static void check_string(const unsigned char *p, const uint8_t *bytes, size_t n,
                         const char *where) {
  char what[200];
  snprintf(what, sizeof what, "string %s: memory is a String", where);
  int ok = matches_string(p, bytes, n);
  check(ok, what);
  if (!ok) return;
  size_t size = 0, cps;
  for (int i = 0; i < 8; i++) size |= (size_t)p[8 + i] << (8 * i);
  valid_utf8(p + 32, size - 1, &cps);
  lean_object *o = (lean_object *)p;
  snprintf(what, sizeof what, "string %s: byteSize", where);
  check(asm_extern_AsmExternTests_Objects_byteSize(o) == size - 1, what);
  snprintf(what, sizeof what, "string %s: length64", where);
  check(asm_extern_AsmExternTests_Objects_length64(o) == cps, what);
  snprintf(what, sizeof what, "string %s: leadBytes", where);
  check(asm_extern_AsmExternTests_Objects_leadBytes(o) == cps, what);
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


/* ---- Arrays of scalars ---- */

enum kind { K_U8, K_U32, K_U64, K_FLOAT };
static const char *kind_name[] = {"Array UInt8", "Array UInt32", "Array UInt64", "Array Float"};

static uint64_t load64(const unsigned char *a) {
  uint64_t v = 0;
  for (int i = 0; i < 8; i++) v |= (uint64_t)a[i] << (8 * i);
  return v;
}

/* The model (`IsArray` in a heap that the memory is a view of), read back from the bytes at `p`,
   for elements whose values (for a `Float`, the stored bit patterns) are `vals[0 .. n)`: a
   nonzero 8-aligned `p` whose `24 + 8 * n` bytes are below `2 ^ 47` (`range_ok`), `n` as eight
   little-endian bytes at `p + 8`, and from `p + 24` one word
   `w` per element: for `UInt8` and `UInt32`, `w = 2 * x + 1` (`lean_box`); for `UInt64` and
   `Float`, a box (`BoxedBytes`): a nonzero 8-aligned `w` whose sixteen bytes are below `2 ^ 47`
   and whose eight bytes at `w + 8` are the value. The heap of the array (with capacity `n`) and its boxes (sixteen bytes each) has no two
   overlapping objects (`LeanHeap.Disjoint`): two element words are the same box or sixteen bytes
   apart, and no box meets the array's `24 + 8 * n` bytes. */
static int matches_array(const unsigned char *p, enum kind k, const uint64_t *vals, size_t n) {
  uintptr_t a = (uintptr_t)p;
  if (p == NULL || a % 8 != 0 || n > PROFILE_TOP / 8 || !range_ok(a, 24 + 8 * n) ||
      load64(p + 8) != n)
    return 0;
  for (size_t i = 0; i < n; i++) {
    uint64_t w = load64(p + 24 + 8 * i);
    if (k == K_U8 || k == K_U32) {
      if (w != 2 * vals[i] + 1) return 0;
    } else {
      if (w == 0 || w % 8 != 0 || !range_ok(w, 16) ||
          load64((const unsigned char *)w + 8) != vals[i])
        return 0;
      if (w + 16 > a && w < a + 24 + 8 * n) return 0;
      for (size_t j = 0; j < i; j++) {
        uint64_t v = load64(p + 24 + 8 * j);
        if (v != w && v + 16 > w && w + 16 > v) return 0;
      }
    }
  }
  return 1;
}

/* The prototypes of the four routines, on the values. */
static uint64_t array_ref(enum kind k, const uint64_t *vals, size_t n) {
  if (k == K_FLOAT) return xor_ref(vals, n);
  uint64_t s = 0;
  for (size_t i = 0; i < n; i++) s += vals[i];
  return s;
}

static uint64_t array_routine(enum kind k, lean_object *o) {
  switch (k) {
  case K_U8: return asm_extern_AsmExternTests_Arrays_sumU8(o);
  case K_U32: return asm_extern_AsmExternTests_Arrays_sumU32(o);
  case K_U64: return asm_extern_AsmExternTests_Arrays_sumU64(o);
  default: return asm_extern_AsmExternTests_Arrays_xorF(o);
  }
}

static void check_array(const unsigned char *p, enum kind k, const uint64_t *vals, size_t n,
                        const char *where) {
  char what[200];
  snprintf(what, sizeof what, "%zu-element %s %s: memory is the array", n, kind_name[k], where);
  int ok = matches_array(p, k, vals, n);
  check(ok, what);
  if (!ok) return;
  snprintf(what, sizeof what, "%zu-element %s %s: the routine", n, kind_name[k], where);
  check(array_routine(k, (lean_object *)p) == array_ref(k, vals, n), what);
}

/* The value of element `i` (for a `Float`, its bit pattern, a NaN with a random sign and payload
   for every seventh). */
static uint64_t elem_value(enum kind k, uint64_t x, size_t i) {
  switch (k) {
  case K_U8: return x & 0xff;
  case K_U32: return x & 0xffffffff;
  case K_U64: return x;
  default: return float_word(x, i);
  }
}

/* The element boxed as Lean's compiler boxes it. */
static lean_object *box_elem(enum kind k, uint64_t v) {
  switch (k) {
  case K_U8: return lean_box((size_t)v);
  case K_U32: return lean_box_uint32((uint32_t)v);
  case K_U64: return lean_box_uint64(v);
  default: {
    double d;
    memcpy(&d, &v, 8);
    return lean_box_float(d);
  }
  }
}

/* An array of `n` elements from the runtime: `lean_alloc_array` filled in place, or
   (`pushed`) `lean_array_push` from `lean_mk_empty_array()`. Every fifth element shares the box
   of the one before. */
static void runtime_array(size_t n, enum kind k, int pushed) {
  uint64_t *vals = malloc(8 * n + 8);
  lean_object *o = pushed ? lean_mk_empty_array() : lean_alloc_array(n, n);
  uint64_t x = n * 4 + k + 1;
  for (size_t i = 0; i < n; i++) {
    x = next(x);
    lean_object *b;
    if (i % 5 == 4) {
      vals[i] = vals[i - 1];
      b = pushed ? lean_array_get_core(o, i - 1) : lean_array_cptr(o)[i - 1];
      lean_inc(b);
    } else {
      vals[i] = elem_value(k, x, i);
      b = box_elem(k, vals[i]);
    }
    if (pushed)
      o = lean_array_push(o, b);
    else
      lean_array_cptr(o)[i] = b;
  }
  char where[80];
  snprintf(where, sizeof where, "(%s, %zu-byte object)",
           pushed ? "lean_array_push" : "lean_alloc_array", 24 + 8 * lean_array_capacity(o));
  check_array((const unsigned char *)o, k, vals, n, where);
  free(vals);
  lean_dec(o);
}

/* Negative controls: the model check rejects an `Array UInt64` holding a scalar box (as for a
   `UInt8`), and an `Array UInt8` holding a pointer to a box. */
static void array_controls(void) {
  uint64_t v = 5;
  lean_object *a = lean_alloc_array(1, 1);
  lean_array_cptr(a)[0] = lean_box(5);
  check(!matches_array((const unsigned char *)a, K_U64, &v, 1),
        "the model check rejects an Array UInt64 holding a scalar box");
  lean_dec(a);
  lean_object *b = lean_alloc_array(1, 1);
  lean_array_cptr(b)[0] = lean_box_uint64(5);
  check(!matches_array((const unsigned char *)b, K_U8, &v, 1),
        "the model check rejects an Array UInt8 holding a pointer");
  lean_dec(b);
}

/* The footprint of an array of `n` elements in a fresh read-only mapping: the array's header on
   an inaccessible page (`header_guarded`), or its words ending where an inaccessible page
   begins. For `UInt64` and `Float`, `n_boxes` boxes (the element `i` points to box `i % n_boxes`,
   so boxes are shared when `n > n_boxes`) follow another inaccessible page, the header of box 0
   on it; the other box headers are junk. */
static void mapped_array(size_t n, enum kind k, int header_guarded) {
  long page = sysconf(_SC_PAGESIZE);
  int boxed = k == K_U64 || k == K_FLOAT;
  size_t n_boxes = boxed ? (n < 64 ? n : 64) : 0;
  size_t arr_pages = (24 + 8 * n + page - 1) / page + 2;
  size_t box_pages = boxed ? (16 * n_boxes + page - 1) / page + 1 : 0;
  size_t span = (arr_pages + box_pages) * page;
  unsigned char *base = mmap(NULL, span, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS,
                             -1, 0);
  if (base == MAP_FAILED) {
    check(0, "mmap");
    return;
  }
  unsigned char *arr_end = base + arr_pages * page; /* the last array page is inaccessible */
  unsigned char *p = header_guarded ? base + page - 8 : arr_end - page - 24 - 8 * n;
  if ((uintptr_t)p % 8 != 0) p -= (uintptr_t)p % 8;
  unsigned char *boxes = arr_end + page - 8; /* box 0's header on the page at arr_end */
  uint64_t *vals = malloc(8 * n + 8);
  uint64_t *bvals = malloc(8 * n_boxes + 8);
  uint64_t x = n * 4 + k + 77;
  for (size_t j = 0; j < n_boxes; j++) {
    x = next(x);
    bvals[j] = elem_value(k, x, j);
    memset(boxes + 16 * j, 0xCD, 8);
    for (int b = 0; b < 8; b++) boxes[16 * j + 8 + b] = (uint8_t)(bvals[j] >> (8 * b));
  }
  for (int i = 0; i < 8; i++) p[8 + i] = (uint8_t)((uint64_t)n >> (8 * i));
  memset(p + 16, 0xAB, 8); /* m_capacity: not read */
  for (size_t i = 0; i < n; i++) {
    uint64_t w;
    if (boxed) {
      vals[i] = bvals[i % n_boxes];
      w = (uint64_t)(uintptr_t)(boxes + 16 * (i % n_boxes));
    } else {
      x = next(x);
      vals[i] = elem_value(k, x, i);
      w = 2 * vals[i] + 1;
    }
    for (int b = 0; b < 8; b++) p[24 + 8 * i + b] = (uint8_t)(w >> (8 * b));
  }
  if (!header_guarded) memset(p, 0xCD, 8);
  mprotect(base, span, PROT_READ);
  mprotect(header_guarded ? base : arr_end - page, page, PROT_NONE);
  if (boxed) mprotect(arr_end, page, PROT_NONE);
  char what[200], where[160];
  snprintf(where, sizeof where, "in a read-only mapping, %s%s",
           header_guarded ? "header on an inaccessible page" : "words against an inaccessible page",
           boxed ? ", a box header on an inaccessible page" : "");
  snprintf(what, sizeof what, "%zu-element %s %s: the pages fault", n, kind_name[k], where);
  check(faults(header_guarded ? p : arr_end - page) && (!boxed || faults(arr_end)), what);
  check_array(p, k, vals, n, where);
  free(vals);
  free(bvals);
  munmap(base, span);
}

/* The guard of an in-place routine reads the 32-bit count at offset 0. */
static_assert(offsetof(lean_object, m_rc) == 0, "m_rc is at offset 0");
static_assert(sizeof(((lean_object *)0)->m_rc) == 4, "m_rc is 32 bits");

/* Whether the guard `cmpl $1, (%rdi); jne fallback` falls through to the fast path on `o`. */
static int guard_fast(lean_object *o) {
  unsigned char fast;
  __asm__ volatile("cmpl $1, (%1)\n\tsete %0" : "=r"(fast) : "r"(o) : "cc", "memory");
  return fast;
}

/* The three variants of the guard that the states below tell apart from it: `jge` and `jle` in
   place of `jne` (fall through when the count is at least 1, or at most 1), and `cmpq $1`. */
static int guard_jge(lean_object *o) {
  unsigned char fast;
  __asm__ volatile("cmpl $1, (%1)\n\tsetge %0" : "=r"(fast) : "r"(o) : "cc", "memory");
  return fast;
}
static int guard_jle(lean_object *o) {
  unsigned char fast;
  __asm__ volatile("cmpl $1, (%1)\n\tsetle %0" : "=r"(fast) : "r"(o) : "cc", "memory");
  return fast;
}
static int guard_cmpq(lean_object *o) {
  unsigned char fast;
  __asm__ volatile("cmpq $1, (%1)\n\tsete %0" : "=r"(fast) : "r"(o) : "cc", "memory");
  return fast;
}

/* One count state: the count is `rc` (with `rc == 0` for "negative" when `neg`), and the guard
   agrees with `lean_is_exclusive`. Records which variants disagree. */
static void count_state(lean_object *o, const char *name, int want_rc, int neg, int *kills) {
  char what[160];
  int rc;
  memcpy(&rc, (const unsigned char *)o, 4);
  snprintf(what, sizeof what, "count %s: m_rc = %d", name, rc);
  check(rc == lean_internal_get_rc(o) && (neg ? rc < 0 : rc == want_rc), what);
  snprintf(what, sizeof what, "count %s: guard %s, lean_is_exclusive %s", name,
           guard_fast(o) ? "fast" : "fallback", lean_is_exclusive(o) ? "true" : "false");
  check(guard_fast(o) == lean_is_exclusive(o), what);
  if (guard_jge(o) != lean_is_exclusive(o)) kills[0] = 1;
  if (guard_jle(o) != lean_is_exclusive(o)) kills[1] = 1;
  if (guard_cmpq(o) != lean_is_exclusive(o)) kills[2] = 1;
}

/* Section 5: the five count states, each on its own fresh `ByteArray`. */
static void count_states(void) {
  int kills[3] = {0, 0, 0};
  lean_object *o = lean_alloc_sarray(1, 8, 8);
  count_state(o, "fresh", 1, 0, kills);
  lean_inc(o);
  count_state(o, "after lean_inc", 2, 0, kills);
  lean_dec(o);
  lean_dec(o);
  o = lean_alloc_sarray(1, 8, 8);
  lean_mark_persistent(o);
  count_state(o, "persistent", 0, 0, kills);
  o = lean_alloc_sarray(1, 8, 8);
  lean_mark_mt(o);
  count_state(o, "after lean_mark_mt", 0, 1, kills);
  lean_dec(o);
  o = lean_alloc_sarray(1, 8, 8);
  lean_inc_ref_n(o, (size_t)INT_MAX);
  count_state(o, "sticky", 0, 1, kills);
  check(lean_internal_get_rc(o) <= LEAN_RC_STICKY, "count sticky: m_rc <= LEAN_RC_STICKY");
  check(kills[0], "count: the states kill `jge` in place of `jne`");
  check(kills[1], "count: the states kill `jle` in place of `jne`");
  check(kills[2], "count: the states kill a 64-bit `cmpq`");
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
  /* Object sizes on both sides of the allocators' limits, in whole element words. */
  size_t elems[] = {0, 1, 2, 13, (MI_SMALL_SIZE_MAX - 24) / 8, (MI_SMALL_SIZE_MAX - 24) / 8 + 1,
                    (LEAN_MAX_SMALL_OBJECT_SIZE - 24) / 8,
                    (LEAN_MAX_SMALL_OBJECT_SIZE - 24) / 8 + 1, 8192, 125000};
  for (int k = K_U8; k <= K_FLOAT; k++) {
    for (size_t i = 0; i < sizeof elems / sizeof elems[0]; i++) {
      runtime_array(elems[i], (enum kind)k, 0);
      runtime_array(elems[i], (enum kind)k, 1);
    }
    size_t amapped[] = {0, 1, 13, 512, 10000};
    for (size_t i = 0; i < sizeof amapped / sizeof amapped[0]; i++) {
      mapped_array(amapped[i], (enum kind)k, 0);
      mapped_array(amapped[i], (enum kind)k, 1);
    }
  }
  array_controls();
  count_states();
  if (failures == 0) {
    printf("all checks passed\n");
    return 0;
  }
  printf("%d checks failed\n", failures);
  return 1;
}
