/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternalTests.USizeRoutines
import all AsmExternalTests.USizeRoutines

/-! # Correspondence: a `USize` routine whose certificate is not under `numBits = 64` -/

public section

namespace Cases.USizeNoPremise

set_option asm_extern.testing.dropPremise true in
@[asm_extern AsmExternalTests.USizeRoutines.xor_spec] def f :=
  AsmExternalTests.USizeRoutines.xor_prototype

end Cases.USizeNoPremise
