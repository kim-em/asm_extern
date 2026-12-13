/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE. */
/* A weak fallback definition with the routine's name and another prototype, and a function that
   calls it. Linked after the facet object, the checked definition wins, so `weak_helper` calls
   the checked routine with a prototype that is not the reader's. LLD's symbol trace (`-y`) shows
   neither the losing weak definition nor this reference. */
#include <stdint.h>
__attribute__((weak, noinline)) uint64_t asm_extern_Routines_inc(uint64_t a, uint64_t b) {
  return a + b;
}
uint64_t weak_helper(uint64_t x) { return asm_extern_Routines_inc(x, 1); }
