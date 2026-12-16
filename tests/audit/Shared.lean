/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
/-! Audit fixture (axioms check, with the audit's memo of each constant's axioms): two
certificates, in a test module, that reach an axiom other than the three allowed ones only through
the constant `fixtureShared`. The audit walks `fixtureFirst._asm_verified` first (the certificates
are audited in the order of their names), and must still reject `fixtureSecond._asm_verified`,
whose closure it finds through the entry of `fixtureShared`. -/

namespace AsmExternTests.AuditFixture

axiom fixtureCheat : False

theorem fixtureShared : 0 = 1 := fixtureCheat.elim

def fixtureFirst (x : UInt64) : UInt64 := x

theorem fixtureFirst._asm_verified : True := (fun _ => trivial) fixtureShared

def fixtureSecond (x : UInt64) : UInt64 := x

theorem fixtureSecond._asm_verified : True := (fun _ => trivial) fixtureShared

end AsmExternTests.AuditFixture
