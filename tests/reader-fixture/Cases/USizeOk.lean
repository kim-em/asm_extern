/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternalTests.USizeRoutines
import all AsmExternalTests.USizeRoutines

/-! # Accepted: a `USize` routine, whose final signature and C prototype use `size_t` -/

public section

namespace Cases.USizeOk

@[asm_extern AsmExternalTests.USizeRoutines.xor_spec] def f :=
  AsmExternalTests.USizeRoutines.xor_prototype

end Cases.USizeOk
