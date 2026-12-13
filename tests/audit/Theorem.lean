/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
/-! Audit fixture (axioms check): a library theorem proved from an axiom other than the three
allowed ones. -/

namespace AsmExternal.AuditFixture

axiom fixtureCheat : False

theorem fixtureLemma : 0 = 1 := fixtureCheat.elim

end AsmExternal.AuditFixture
