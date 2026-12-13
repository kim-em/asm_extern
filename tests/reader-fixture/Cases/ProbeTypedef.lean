/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternalTests.USizeRoutines
import all AsmExternalTests.USizeRoutines

/-! # A configuration fixture: see the library `ProbeTypedef` in `lakefile.lean` -/

public section

namespace Cases.ProbeTypedef

@[asm_extern AsmExternalTests.USizeRoutines.xor_spec] def f :=
  AsmExternalTests.USizeRoutines.xor_prototype

end Cases.ProbeTypedef
