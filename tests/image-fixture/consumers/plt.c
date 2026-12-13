/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE. */
/* A consumer component that calls the provider's routine by name, through the PLT. */
#include <stdint.h>
uint64_t asm_extern_Routines_inc(uint64_t);
uint64_t via_plt(uint64_t x) { return asm_extern_Routines_inc(x); }
