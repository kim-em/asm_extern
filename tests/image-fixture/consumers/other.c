/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE. */
/* A second definition of the routine's symbol, linked ahead of the facet object. Compiled with
   `-DWEAK` it is a weak definition, which the linker lets the checked one override; otherwise
   it is a duplicate definition. */
#include <stdint.h>
#ifdef WEAK
__attribute__((weak))
#endif
uint64_t asm_extern_Routines_inc(uint64_t x) { return x + 1000; }
