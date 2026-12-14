/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
*/

/*
The runtime-to-model fixture for borrowed `ByteArray`s (`docs/objects.md` §7), linked by
`run.sh` with the object-checked aggregates of `FNV1a` and `AsmExternalTests.Objects` and with
Lean's runtime.

1. For objects allocated by the runtime (`lean_alloc_sarray`) with sizes on both sides of
   mimalloc's small-size limit `MI_SMALL_SIZE_MAX` and of `LEAN_MAX_SMALL_OBJECT_SIZE`, so through
   each of the runtime's allocation paths, the bytes in memory are those of the model `leanByteArray p bs`: a nonzero 8-aligned `p`, `m_size` as eight little-endian bytes at
   `p + 8` and the data at `p + 24`; and `fnv1a` and `sizeSum` (with an aliased pair) agree with
   reference implementations in C.
2. Objects placed by hand in a read-only mapping, against inaccessible pages: the data ending
   at most 7 bytes (for a multiple of 8, exactly) before an inaccessible page, and the header (`m_rc` and the
   rest of the first eight bytes) on an inaccessible page. A routine that reads only the
   footprint runs there.

The compacted form (objects in an `.olean`-style region) is covered from Lean by
`examples/FNV1a/FNV1aDemo.lean`.
*/

#define _DEFAULT_SOURCE /* MAP_ANONYMOUS */
#include <lean/lean.h>
#include <stdint.h>
#include <stdio.h>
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

/* The model `leanByteArray p bs`, read back from the bytes at `p`. */
static int matches_model(const unsigned char *p, const uint8_t *bs, size_t n) {
  uint64_t size = 0;
  for (int i = 0; i < 8; i++) size |= (uint64_t)p[8 + i] << (8 * i);
  return p != NULL && (uintptr_t)p % 8 == 0 && (uintptr_t)p + 24 + n >= (uintptr_t)p &&
         size == n && memcmp(p + 24, bs, n) == 0;
}

static void runtime_object(size_t n) {
  lean_object *o = lean_alloc_sarray(1, n, n);
  uint8_t *data = lean_sarray_cptr(o);
  uint64_t x = n + 1;
  for (size_t i = 0; i < n; i++) {
    x = next(x);
    data[i] = (uint8_t)x;
  }
  char what[160];
  snprintf(what, sizeof what, "%zu-byte array (%zu-byte object): memory is leanByteArray", n,
           24 + n);
  check(matches_model((const unsigned char *)o, data, n), what);
  snprintf(what, sizeof what, "%zu-byte array (%zu-byte object): fnv1a", n, 24 + n);
  check(asm_extern_ByteArray_fnv1a(o) == fnv1a_ref(data, n), what);
  snprintf(what, sizeof what, "%zu-byte array (%zu-byte object): sizeSum of an aliased pair", n,
           24 + n);
  check(asm_extern_AsmExternalTests_Objects_sizeSum(o, o) == 2 * (uint64_t)n, what);
  lean_dec(o);
}

/* Builds the footprint of an `n`-byte array in a fresh mapping, made read-only, so that the data
   ends at the end of a page followed by an inaccessible page, or (`header_guarded`) so that the
   first eight bytes of the object lie on an inaccessible page. */
static void mapped_object(size_t n, int header_guarded) {
  long page = sysconf(_SC_PAGESIZE);
  size_t span = ((24 + n + page - 1) / page + 2) * page;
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
    p = base + span - page - 24 - n; /* data ends where the last page, inaccessible, begins */
  if ((uintptr_t)p % 8 != 0) p -= (uintptr_t)p % 8; /* only when !header_guarded */
  uint8_t bytes[8];
  for (int i = 0; i < 8; i++) bytes[i] = (uint8_t)((uint64_t)n >> (8 * i));
  memcpy(p + 8, bytes, 8);
  memset(p + 16, 0xAB, 8); /* m_capacity: not read */
  uint64_t x = n + 99;
  for (size_t i = 0; i < n; i++) {
    x = next(x);
    p[24 + i] = (uint8_t)x;
  }
  if (!header_guarded) memset(p, 0xCD, 8);
  mprotect(base, span, PROT_READ);
  if (header_guarded)
    mprotect(base, page, PROT_NONE);
  else
    mprotect(base + span - page, page, PROT_NONE);
  char what[160];
  snprintf(what, sizeof what, "%zu-byte array in a read-only mapping, %s: the page faults", n,
           header_guarded ? "header on an inaccessible page" : "data against an inaccessible page");
  check(faults(header_guarded ? p : base + span - page), what);
  snprintf(what, sizeof what, "%zu-byte array in a read-only mapping, %s: fnv1a", n,
           header_guarded ? "header on an inaccessible page" : "data against an inaccessible page");
  check(asm_extern_ByteArray_fnv1a((lean_object *)p) == fnv1a_ref(p + 24, n), what);
  snprintf(what, sizeof what, "%zu-byte array in a read-only mapping, %s: sizeSum", n,
           header_guarded ? "header on an inaccessible page" : "data against an inaccessible page");
  check(asm_extern_AsmExternalTests_Objects_sizeSum((lean_object *)p, (lean_object *)p) ==
            2 * (uint64_t)n,
        what);
  munmap(base, span);
}

int main(void) {
  setvbuf(stdout, NULL, _IONBF, 0);
  lean_initialize_runtime_module();
  size_t sizes[] = {0, 1, 7, 8, 100, MI_SMALL_SIZE_MAX - 24, MI_SMALL_SIZE_MAX - 23,
                    LEAN_MAX_SMALL_OBJECT_SIZE - 24, LEAN_MAX_SMALL_OBJECT_SIZE - 23, 65536,
                    1000000};
  for (size_t i = 0; i < sizeof sizes / sizeof sizes[0]; i++) runtime_object(sizes[i]);
  size_t mapped[] = {0, 1, 13, 4096, 10000};
  for (size_t i = 0; i < sizeof mapped / sizeof mapped[0]; i++) {
    mapped_object(mapped[i], 0);
    mapped_object(mapped[i], 1);
  }
  if (failures == 0) {
    printf("all checks passed\n");
    return 0;
  }
  printf("%d checks failed\n", failures);
  return 1;
}
