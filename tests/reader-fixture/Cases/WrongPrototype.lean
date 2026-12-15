/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.Inc

/-! # Correspondence: the manifest's `prototype` is not the definition's value -/

namespace Cases.WrongPrototype

set_option asm_extern.testing.recordPrototype "AsmExternTests.Inc.prog" in
@[asm_extern AsmExternTests.Inc.inc.spec] def f := AsmExternTests.Inc.inc.prototype

end Cases.WrongPrototype
