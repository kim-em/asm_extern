/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal

/-! # Helpers for the freeze tests: one definition with a hidden body, one exposed -/

public section

namespace AsmExternalTests.FreezeHelper

/-- A public definition whose body is not exposed to importers. -/
def hiddenBody : Program := [.label "f", .instr (.regular .W64 .W64 .ret)]

/-- A public definition whose body is exposed. -/
@[expose] def exposedBody : Program := [.label "f", .instr (.regular .W64 .W64 .ret)]

end AsmExternalTests.FreezeHelper
