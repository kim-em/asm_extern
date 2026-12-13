/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
/-! Audit fixture (extern check): a hand-written `@[extern]` in the library. -/

namespace AsmExternal.AuditFixture

@[extern "lean_nat_add"] def fixtureAdd (a b : Nat) : Nat := a + b

end AsmExternal.AuditFixture
