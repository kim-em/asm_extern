/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternTests.USizeRoutines
import all AsmExternTests.USizeRoutines

/-! # A configuration fixture: see the library `ProbeTypedef` in `lakefile.lean` -/

public section

namespace Cases.ProbeTypedef

@[asm_extern AsmExternTests.USizeRoutines.usizeXor.spec] def f :=
  AsmExternTests.USizeRoutines.usizeXor.prototype

end Cases.ProbeTypedef
