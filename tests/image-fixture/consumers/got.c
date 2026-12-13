/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE. */
/* A consumer component that takes the address of the provider's routine, through a GOT entry
   (`R_X86_64_GLOB_DAT`). */
#include <stdint.h>
uint64_t asm_extern_Routines_inc(uint64_t);
uint64_t (*via_got(void))(uint64_t) { return &asm_extern_Routines_inc; }
