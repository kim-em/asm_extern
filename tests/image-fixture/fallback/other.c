/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE. */
/* A definition of the fallback symbol in another object than the declaring module's. */
#include <stdint.h>

uint64_t asm_extern_fallback_foo(uint64_t x) { return x + 200; }
