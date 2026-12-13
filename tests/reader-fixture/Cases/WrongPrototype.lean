/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternalTests.Inc

/-! # Correspondence: the manifest's `prototype` is not the definition's value -/

namespace Cases.WrongPrototype

set_option asm_extern.testing.recordPrototype "AsmExternalTests.Inc.prog" in
@[asm_extern AsmExternalTests.Inc.inc_spec] def f := AsmExternalTests.Inc.inc_prototype

end Cases.WrongPrototype
