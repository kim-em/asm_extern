/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Routines.Inc

/-! # A caller of the routine in another library and module -/

public section

namespace Caller

/-- Twice the routine, so that its object calls the routine. -/
def incTwice (x : UInt64) : UInt64 := Routines.inc (Routines.inc x)

end Caller
