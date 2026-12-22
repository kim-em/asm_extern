/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE. */
/* A definition of the fallback symbol in another object than the declaring module's; with
   `-DEVIL`, a function `evil` that `--defsym` or a linker script can make the fallback symbol. */
#include <stdint.h>

#define LEAN_EXPORT __attribute__((visibility("default")))
typedef struct lean_object { int32_t m_rc; uint32_t m_other; } lean_object;

#ifdef EVIL
LEAN_EXPORT lean_object* evil(lean_object* o) { return o + 1; }
#else
LEAN_EXPORT lean_object* asm_extern__fallback_foo(lean_object* o) { return o + 2; }
#endif
