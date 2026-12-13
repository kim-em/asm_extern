/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

/-! # Correspondence: a reserved symbol written so that it is not a canonical C identifier

Lean writes the entry into the C file verbatim, so `" asm_extern_x"` names the C symbol
`asm_extern_x`. The reader rejects every `standard` entry that is not a canonical C identifier. -/

namespace Cases.NonCanonical

def x_impl (a : UInt64) : UInt64 := a

@[extern " asm_extern_x"] def x := x_impl

end Cases.NonCanonical
