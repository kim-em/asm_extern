/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The raw-NaN harness of `docs/floats.md` §9. It calls the `Float32` fixtures of
`tests/AsmExternalTests/Float.lean` through their C symbols, linked from the module's
object-checked aggregate, with argument bit patterns that Lean's runtime cannot produce (signalling
NaNs, NaNs with either sign and any payload), and checks the returned bits: exactly 0x7fc00000 for
a NaN result, bit-exact otherwise. Bits are moved with `memcpy`, so no floating-point operation
touches them on the way in or out.
*/
#include <stdint.h>
#include <stdio.h>
#include <string.h>

float asm_extern_AsmExternalTests_Float_fabs(float);
float asm_extern_AsmExternalTests_Float_fmin(float, float);
float asm_extern_AsmExternalTests_Float_fminOne(float);

static float of_bits(uint32_t b) { float f; memcpy(&f, &b, 4); return f; }
static uint32_t to_bits(float f) { uint32_t b; memcpy(&b, &f, 4); return b; }

static int is_nan(uint32_t b) { return (b & 0x7fffffffu) > 0x7f800000u; }

/* The order key: a monotone map from non-NaN patterns to unsigned integers (-0 below +0). */
static uint32_t key(uint32_t b) { return (b & 0x80000000u) ? ~b : (b | 0x80000000u); }

static uint32_t exp_fabs(uint32_t a) { return is_nan(a) ? 0x7fc00000u : (a & 0x7fffffffu); }

static uint32_t exp_fmin(uint32_t a, uint32_t b) {
  if (is_nan(a) || is_nan(b)) return 0x7fc00000u;
  return key(b) < key(a) ? b : a;
}

static const uint32_t pats[] = {
  /* NaNs: signalling and quiet, both signs, several payloads */
  0x7f800001u, 0xff800001u, 0x7fa00000u, 0xffa00000u, 0x7fbfffffu, 0xffbfffffu,
  0x7fc00000u, 0xffc00000u, 0x7fc00001u, 0xffd23456u, 0x7fffffffu, 0xffffffffu,
  /* zeros, infinities, subnormals, normals */
  0x00000000u, 0x80000000u, 0x7f800000u, 0xff800000u, 0x00000001u, 0x80000001u,
  0x007fffffu, 0x807fffffu, 0x00800000u, 0x3f800000u, 0xbf800000u, 0x40200000u,
  0xc0200000u, 0x7f7fffffu, 0xff7fffffu, 0x3f7fffffu, 0x3f800001u,
};

int main(void) {
  const int n = (int)(sizeof pats / sizeof pats[0]);
  int failures = 0, checks = 0;
  for (int i = 0; i < n; i++) {
    uint32_t a = pats[i];
    uint32_t r = to_bits(asm_extern_AsmExternalTests_Float_fabs(of_bits(a)));
    checks++;
    if (r != exp_fabs(a)) {
      printf("fabs(0x%08x) = 0x%08x, expected 0x%08x\n", a, r, exp_fabs(a));
      failures++;
    }
    r = to_bits(asm_extern_AsmExternalTests_Float_fminOne(of_bits(a)));
    checks++;
    if (r != exp_fmin(a, 0x3f800000u)) {
      printf("fminOne(0x%08x) = 0x%08x, expected 0x%08x\n", a, r, exp_fmin(a, 0x3f800000u));
      failures++;
    }
    for (int j = 0; j < n; j++) {
      uint32_t b = pats[j];
      r = to_bits(asm_extern_AsmExternalTests_Float_fmin(of_bits(a), of_bits(b)));
      checks++;
      if (r != exp_fmin(a, b)) {
        printf("fmin(0x%08x, 0x%08x) = 0x%08x, expected 0x%08x\n", a, b, r, exp_fmin(a, b));
        failures++;
      }
    }
  }
  printf("rawnan: %d checks, %d failures\n", checks, failures);
  return failures != 0;
}
