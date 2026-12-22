/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE. */
/* A definition of the fallback symbol in another object than the declaring module's; with
   `-DEVIL`, a function `evil` that `--defsym` or a linker script can make the fallback symbol. */
#include <stdint.h>

#ifdef EVIL
__attribute__((visibility("default"))) uint64_t evil(uint64_t x) { return x + 666; }
#else
__attribute__((visibility("default"))) uint64_t asm_extern_fallback_foo(uint64_t x) {
  return x + 200;
}
#endif
