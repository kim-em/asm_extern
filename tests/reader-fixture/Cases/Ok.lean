/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternalTests.Inc
import all AsmExternalTests.Inc

/-! # Accepted: the control case, and the fixture for a missing `.olean.private` part (it is a `module`, see below)

-/

public section

namespace Cases.Ok

@[asm_extern AsmExternalTests.Inc.inc_spec] def f := AsmExternalTests.Inc.inc_prototype

end Cases.Ok
