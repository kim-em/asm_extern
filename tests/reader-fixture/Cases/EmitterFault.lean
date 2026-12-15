/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.Inc

/-! # Object check: one operand changed in the emitted source only

The facet's object check rejects the object.
-/

namespace Cases.EmitterFault

set_option asm_extern.testing.emitterFault true in
@[asm_extern AsmExternTests.Inc.inc.spec] def f := AsmExternTests.Inc.inc.prototype

end Cases.EmitterFault
