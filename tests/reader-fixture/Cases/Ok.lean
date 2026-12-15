/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternTests.Inc
import all AsmExternTests.Inc

/-! # Accepted: the control case, and the fixture for a missing `.olean.private` part (it is a `module`, see below)

-/

public section

namespace Cases.Ok

@[asm_extern AsmExternTests.Inc.inc.spec] def f := AsmExternTests.Inc.inc.prototype

end Cases.Ok
