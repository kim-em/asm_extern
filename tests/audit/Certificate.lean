/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
/-! Audit fixture (axioms check): a certificate, in a test module, proved from an axiom other
than the three allowed ones. -/

namespace AsmExternalTests.AuditFixture

axiom fixtureCheat : False

def fixtureRoutine (x : UInt64) : UInt64 := x

theorem fixtureRoutine._asm_verified : True := fixtureCheat.elim

end AsmExternalTests.AuditFixture
