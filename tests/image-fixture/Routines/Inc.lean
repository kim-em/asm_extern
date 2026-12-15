/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternTests.Inc
import all AsmExternTests.Inc

/-! # The routine of the image fixtures, and an entry point for C consumers -/

public section

namespace Routines

@[asm_extern AsmExternTests.Inc.inc.spec] def inc := AsmExternTests.Inc.inc.prototype

/-- Called by the C consumers of the shared library (`consumers/consumer.c`). It calls the routine
from inside the shared library, so the call binds to the routine's hidden definition there. -/
@[export provider_inc] def providerInc (x : UInt64) : UInt64 := inc x

end Routines
