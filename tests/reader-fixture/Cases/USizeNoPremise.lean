/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternTests.USizeRoutines
import all AsmExternTests.USizeRoutines

/-! # Correspondence: a `USize` routine whose certificate is not under `numBits = 64` -/

public section

namespace Cases.USizeNoPremise

set_option asm_extern.testing.dropPremise true in
@[asm_extern AsmExternTests.USizeRoutines.usizeXor.spec] def f :=
  AsmExternTests.USizeRoutines.usizeXor.prototype

end Cases.USizeNoPremise
