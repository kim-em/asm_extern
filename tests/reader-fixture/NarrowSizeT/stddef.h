/* Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.

   A <stddef.h> whose size_t is 32 bits, while the compiler's __SIZE_TYPE__ stays 64 bits: found
   first through `-I` by the library `ProbeTypedef` (see `lakefile.lean`). */
typedef unsigned int size_t;
