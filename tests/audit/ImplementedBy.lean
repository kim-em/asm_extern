/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
/-! Audit fixture (extern check): a hand-written `@[implemented_by]` in the library. -/

namespace AsmExternal.AuditFixture

def fixtureOther (n : Nat) : Nat := n + 2

@[implemented_by fixtureOther] def fixtureSucc (n : Nat) : Nat := n + 1

end AsmExternal.AuditFixture
