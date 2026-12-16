/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Kim Morrison
 *
 * The index of the first byte at which two Lean `ByteArray`s differ, sixteen bytes at a time with
 * SSE2: within the bytes of their whole common 16-byte blocks, or the number of those bytes if
 * there is none.
 *
 * mismatch16.s is the unedited output of
 *
 *     clang -O2 -falign-loops=1 -fno-asynchronous-unwind-tables -fno-addrsig -fno-ident -S mismatch16.c
 *
 * with clang 15.0.7 on x86-64 Linux. Run ./regenerate.sh to reproduce it. `-falign-loops=1` keeps
 * clang from padding the loop to a 16-byte boundary: `include_asm` rejects alignment directives
 * inside a routine.
 */
#include <emmintrin.h>
#include <stddef.h>
#include <stdint.h>

/* A Lean `ByteArray` object (`lean_sarray_object` in `lean.h`). */
typedef struct {
  uint64_t header;
  size_t size;
  size_t capacity;
  uint8_t data[];
} bytearray;

size_t mismatch16(const bytearray *a, const bytearray *b) {
  size_t n = a->size < b->size ? a->size : b->size;
  n &= ~(size_t)15;
  for (size_t i = 0; i < n; i += 16) {
    __m128i x = _mm_loadu_si128((const __m128i *)(a->data + i));
    __m128i y = _mm_loadu_si128((const __m128i *)(b->data + i));
    unsigned m = (unsigned)_mm_movemask_epi8(_mm_cmpeq_epi8(x, y)) ^ 0xffffu;
    if (m) return i + (size_t)__builtin_ctz(m);
  }
  return n;
}
