/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternTests.USizeRoutines
import all AsmExternTests.USizeRoutines

/-! # Accepted: a `USize` routine, whose final signature and C prototype use `size_t` -/

public section

namespace Cases.USizeOk

@[asm_extern AsmExternTests.USizeRoutines.usizeXor.spec] def f :=
  AsmExternTests.USizeRoutines.usizeXor.prototype

end Cases.USizeOk
