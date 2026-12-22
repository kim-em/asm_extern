/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE. */
/* The C object of the module `Fb.Mod` that declares the in-place routine `asm_extern_foo`: it
   defines the routine's fallback symbol, as the exported function of the generated wrapper, and
   calls the routine. `asm_extern_foo(o)` returns `o` if the reference count of `o` (its first
   32-bit word) is 1, and otherwise jumps to the fallback, which returns `&copy`. */
#include <stdint.h>
#include <stdio.h>

#define LEAN_EXPORT __attribute__((visibility("default")))
typedef struct lean_object { int32_t m_rc; uint32_t m_other; } lean_object;

lean_object* asm_extern_foo(lean_object*);
LEAN_EXPORT lean_object* asm_extern__fallback_foo(lean_object*);

static lean_object copy = {1, 0};

#ifndef NO_FALLBACK
LEAN_EXPORT lean_object* asm_extern__fallback_foo(lean_object* o) {
  (void)o;
  return &copy;
}
#endif

int main(void) {
  lean_object exclusive = {1, 0}, shared = {2, 0};
  if (asm_extern_foo(&exclusive) != &exclusive || asm_extern_foo(&shared) != &copy) {
    puts("fallback fixture: wrong result");
    return 1;
  }
  return 0;
}
