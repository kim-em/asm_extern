/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE. */
/* The C object of the module `Fb.Mod` that declares the routine `asm_extern_foo`: it defines the
   routine's fallback symbol and calls the routine. `asm_extern_foo(x)` returns `x` if `x = 1`,
   and otherwise jumps to the fallback, which returns `x + 100`. */
#include <stdint.h>
#include <stdio.h>

uint64_t asm_extern_foo(uint64_t);

#ifndef NO_FALLBACK
/* Default visibility, as `LEAN_EXPORT` gives an `@[export]` definition. */
__attribute__((visibility("default"))) uint64_t asm_extern_fallback_foo(uint64_t x) {
  return x + 100;
}
#endif

int main(void) {
  if (asm_extern_foo(1) != 1 || asm_extern_foo(5) != 105) {
    puts("fallback fixture: wrong result");
    return 1;
  }
  return 0;
}
