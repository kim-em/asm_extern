/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

/-! # Correspondence: an inline extern entry that writes a reserved symbol

Lean pastes an inline entry's text into the caller's C, so it could call `asm_extern_x` without a
`standard` entry naming it. The reader rejects every inline entry that mentions the reserved
prefix. -/

namespace Cases.InlinePrefix

def x_impl (a : UInt64) : UInt64 := a

@[extern c inline "asm_extern_x(#1)"] def x := x_impl

end Cases.InlinePrefix
