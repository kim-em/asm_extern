/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternalTests.Inc
import all AsmExternalTests.Inc

/-! # A routine for the leftover-aggregate fixture

Under `-K leftover=1`, the library `Stale` does not build its `asm_extern.o` aggregate, but links
the one an earlier build left in `.lake` through `moreLinkObjs`. The image check must reject it. -/

public section

namespace Stale

@[asm_extern AsmExternalTests.Inc.inc_spec] def inc := AsmExternalTests.Inc.inc_prototype

end Stale
