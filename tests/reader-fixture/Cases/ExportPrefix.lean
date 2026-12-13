/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

/-! # Correspondence: a Lean function exported under the reserved prefix -/

namespace Cases.ExportPrefix

@[export asm_extern_y] def y (a : UInt64) : UInt64 := a

end Cases.ExportPrefix
