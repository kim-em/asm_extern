/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE. */
/* A consumer executable that defines its own `asm_extern_Routines_inc`, competing with the
   provider's hidden routine (docs/soundness.md §9.4). The provider's internal call, through
   `provider_inc`, must still run the checked routine. */
#include <stdint.h>
#include <stdio.h>
uint64_t provider_inc(uint64_t);
uint64_t asm_extern_Routines_inc(uint64_t x) { return x + 1000; }
int main(void) {
  uint64_t a = provider_inc(41), b = asm_extern_Routines_inc(41);
  printf("provider_inc(41) = %llu, consumer's asm_extern_Routines_inc(41) = %llu\n",
         (unsigned long long)a, (unsigned long long)b);
  return a == 42 && b == 1041 ? 0 : 1;
}
