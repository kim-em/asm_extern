/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

/-! # Correspondence: a hand-written `@[extern]` with the reserved prefix and no certificate -/

namespace Cases.ReservedPrefix

def x_impl (a : UInt64) : UInt64 := a

@[extern "asm_extern_x"] def x := x_impl

end Cases.ReservedPrefix
