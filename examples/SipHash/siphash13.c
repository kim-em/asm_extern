/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Kim Morrison
 *
 * SipHash-1-3 of one 8-byte little-endian message word under the 128-bit key (k0, k1),
 * written as in the reference implementation of Aumasson and Bernstein.
 *
 * siphash13.s is the unedited output of
 *
 *     clang -O2 -fno-asynchronous-unwind-tables -fno-addrsig -fno-ident -S siphash13.c
 *
 * with clang 15.0.7 on x86-64 Linux. Run ./regenerate.sh to reproduce it.
 */
#include <stdint.h>

#define ROTL(x, b) (uint64_t)(((x) << (b)) | ((x) >> (64 - (b))))

#define SIPROUND                                                                                   \
  do {                                                                                             \
    v0 += v1; v1 = ROTL(v1, 13); v1 ^= v0; v0 = ROTL(v0, 32);                                      \
    v2 += v3; v3 = ROTL(v3, 16); v3 ^= v2;                                                         \
    v0 += v3; v3 = ROTL(v3, 21); v3 ^= v0;                                                         \
    v2 += v1; v1 = ROTL(v1, 17); v1 ^= v2; v2 = ROTL(v2, 32);                                      \
  } while (0)

uint64_t siphash13(uint64_t k0, uint64_t k1, uint64_t m) {
  uint64_t v0 = k0 ^ 0x736f6d6570736575ULL;
  uint64_t v1 = k1 ^ 0x646f72616e646f6dULL;
  uint64_t v2 = k0 ^ 0x6c7967656e657261ULL;
  uint64_t v3 = k1 ^ 0x7465646279746573ULL;
  uint64_t b = ((uint64_t)8) << 56; /* the final block: the message length, 8, in the top byte */

  v3 ^= m; SIPROUND; v0 ^= m;       /* compression: c = 1 round per block */
  v3 ^= b; SIPROUND; v0 ^= b;
  v2 ^= 0xff;                       /* finalization: d = 3 rounds */
  SIPROUND; SIPROUND; SIPROUND;
  return v0 ^ v1 ^ v2 ^ v3;
}
