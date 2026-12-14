/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
*/

/*
The runtime-to-model fixture for borrowed `ByteArray`s and `FloatArray`s (`docs/objects.md`
§7), linked by `run.sh` with the object-checked aggregates of `FNV1a` and
`AsmExternalTests.Objects` and with Lean's runtime.

1. For objects allocated by the runtime (`lean_alloc_sarray`) with sizes on both sides of
   mimalloc's small-size limit `MI_SMALL_SIZE_MAX` and of `LEAN_MAX_SMALL_OBJECT_SIZE`, so through
   each of the runtime's allocation paths, the bytes in memory are those of the model
   `leanByteArray p bs` or `leanFloatArray p xs`: a nonzero 8-aligned `p`, `m_size` as eight
   little-endian bytes at `p + 8` and the data at `p + 24` (for a `FloatArray`, the bit pattern
   of each element as eight little-endian bytes); and `fnv1a`, `sizeSum` (with an aliased pair)
   and `xorBits` agree with reference implementations in C.
2. Objects placed by hand in a read-only mapping, against inaccessible pages: the data ending
   at most 7 bytes (for a multiple of 8, exactly) before an inaccessible page, and the header
   (`m_rc` and the rest of the first eight bytes) on an inaccessible page. A routine that reads only the
   footprint runs there.

The compacted form (objects in an `.olean`-style region) is covered from Lean, by
`examples/FNV1a/FNV1aDemo.lean` for `ByteArray` and by `tests/AsmExternalTests/Main.lean` for
`FloatArray`.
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
  if (failures == 0) {
    printf("all checks passed\n");
    return 0;
  }
  printf("%d checks failed\n", failures);
  return 1;
}
