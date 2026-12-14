/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The C side of the milestone-5c signatures (`docs/soundness.md` §10). It calls the routines of
`tests/AsmExternalTests/Signatures.lean` through their C symbols, linked from the module's
object-checked aggregate, with the C types that Lean's C backend declares for them: an
enumeration is its constructor index in a `uint8_t`, a single-field structure or `Subtype` its
field, a signed type its two's-complement bits in the unsigned type of its width (`ISize` in a
`size_t`), `Char` its scalar value in a `uint32_t`, and an erased `Prop` argument has no C
parameter. `stackMix` takes three arguments on the stack (`docs/stack.md`), which the C compiler
places there by the psABI. `run.sh` checks that the declarations below are exactly the ones in the module's
generated C, so the two sides agree on the lowering.
*/
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

uint8_t asm_extern_AsmExternalTests_Signatures_next(uint8_t);
uint8_t asm_extern_AsmExternalTests_Signatures_swap(uint8_t);
uint64_t asm_extern_AsmExternalTests_Signatures_low32(uint64_t);
uint64_t asm_extern_AsmExternalTests_Signatures_addM(uint64_t, uint64_t);
uint64_t asm_extern_AsmExternalTests_Signatures_subLow32(uint64_t);
uint64_t asm_extern_AsmExternalTests_Signatures_clamp(uint64_t);
uint8_t asm_extern_AsmExternalTests_Signatures_neg8(uint8_t);
uint16_t asm_extern_AsmExternalTests_Signatures_add16(uint16_t, uint16_t);
uint32_t asm_extern_AsmExternalTests_Signatures_sub32(uint32_t, uint32_t);
uint64_t asm_extern_AsmExternalTests_Signatures_sar1(uint64_t);
uint64_t asm_extern_AsmExternalTests_Signatures_isizeToInt64(size_t);
uint32_t asm_extern_AsmExternalTests_Signatures_charVal(uint32_t);
uint64_t asm_extern_AsmExternalTests_Signatures_stackMix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, double, double, double, double, double, double, double, double, double, uint64_t, uint8_t);

static int checks = 0, failures = 0;

static void check(const char *what, uint64_t actual, uint64_t expected) {
  checks++;
  if (actual != expected) {
    printf("%s = 0x%llx, expected 0x%llx\n", what, (unsigned long long)actual,
           (unsigned long long)expected);
    failures++;
  }
}

int main(void) {
  /* `Color`: red, green, blue are 0, 1, 2; `next` rotates them. */
  check("next red", asm_extern_AsmExternalTests_Signatures_next(0), 1);
  check("next green", asm_extern_AsmExternalTests_Signatures_next(1), 2);
  check("next blue", asm_extern_AsmExternalTests_Signatures_next(2), 0);
  /* `Ordering`: lt, eq, gt are 0, 1, 2. */
  check("swap lt", asm_extern_AsmExternalTests_Signatures_swap(0), 2);
  check("swap eq", asm_extern_AsmExternalTests_Signatures_swap(1), 1);
  check("swap gt", asm_extern_AsmExternalTests_Signatures_swap(2), 0);
  /* The proof `h : x.toNat < 2 ^ 32` is not passed. */
  check("low32 0xffffffff", asm_extern_AsmExternalTests_Signatures_low32(0xffffffffu), 0xffffffffu);
  check("subLow32 0x80000000", asm_extern_AsmExternalTests_Signatures_subLow32(0x80000000u),
        0x80000000u);
  /* `Meters` is its field. */
  check("addM", asm_extern_AsmExternalTests_Signatures_addM(UINT64_MAX, 3), 2);
  check("clamp 7", asm_extern_AsmExternalTests_Signatures_clamp(7), 7);
  check("clamp 256", asm_extern_AsmExternalTests_Signatures_clamp(256), 255);
  check("clamp 2^63", asm_extern_AsmExternalTests_Signatures_clamp(1ull << 63), 255);
  /* Signed types, as bits. */
  check("neg8 -128", asm_extern_AsmExternalTests_Signatures_neg8((uint8_t)(int8_t)-128), 0x80);
  check("neg8 5", asm_extern_AsmExternalTests_Signatures_neg8(5), (uint8_t)(int8_t)-5);
  check("add16 32767 1", asm_extern_AsmExternalTests_Signatures_add16(32767, 1), 0x8000);
  check("sub32 5 7", asm_extern_AsmExternalTests_Signatures_sub32(5, 7), (uint32_t)(int32_t)-2);
  check("sar1 -7", asm_extern_AsmExternalTests_Signatures_sar1((uint64_t)(int64_t)-7),
        (uint64_t)(int64_t)-4);
  check("isizeToInt64 -1", asm_extern_AsmExternalTests_Signatures_isizeToInt64((size_t)-1),
        UINT64_MAX);
  /* `Char` is its scalar value. */
  check("charVal U+10FFFF", asm_extern_AsmExternalTests_Signatures_charVal(0x10ffffu), 0x10ffffu);
  /* Stack arguments: `x8`, `a6` and `a7` (a `uint8_t`) are on the stack; the result is
     `a6 + a7`. */
  check("stackMix",
        asm_extern_AsmExternalTests_Signatures_stackMix(1, 2, 3, 4, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0,
                                                        1.5, UINT64_MAX, 255),
        254);
  check("stackMix a7 = 7",
        asm_extern_AsmExternalTests_Signatures_stackMix(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                                                        0, 1000, 7),
        1007);
  printf("signatures: %d checks, %d failures\n", checks, failures);
  return failures != 0;
}
