/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternalTests.Inc
import all AsmExternalTests.Inc

/-! # A configuration fixture: see the library `AllowedFlags` in `lakefile.lean` -/

public section

namespace Cases.AllowedFlags

@[asm_extern AsmExternalTests.Inc.inc_spec] def f := AsmExternalTests.Inc.inc_prototype

end Cases.AllowedFlags
