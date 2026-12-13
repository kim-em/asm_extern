/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternalTests.Inc
import all AsmExternalTests.Inc

/-! # The routine of the image fixtures, and an entry point for C consumers -/

public section

namespace Routines

@[asm_extern AsmExternalTests.Inc.inc_spec] def inc := AsmExternalTests.Inc.inc_prototype

/-- Called by the C consumers of the shared library (`consumers/consumer.c`). It calls the routine
from inside the shared library, so the call binds to the routine's hidden definition there. -/
@[export provider_inc] def providerInc (x : UInt64) : UInt64 := inc x

end Routines
