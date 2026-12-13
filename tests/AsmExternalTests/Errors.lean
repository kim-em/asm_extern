/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternalTests.Inc

/-! # `@[asm_extern]` rejects specs that do not prove the right thing -/

open AsmExternal AsmExternalTests

public section

namespace AsmExternalTests.Errors

-- A different function.
/--
error: asm_extern: `AsmExternalTests.Inc.inc_spec` is about
  Inc.inc_prototype
which is not definitionally equal to `AsmExternalTests.Errors.plusTwo`
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def plusTwo (x : UInt64) : UInt64 := x + 2

-- A different type.
/--
error: asm_extern: `AsmExternalTests.Inc.inc_spec` is about a function of type
  UInt64 → UInt64
but `AsmExternalTests.Errors.inc32` has type
  UInt32 → UInt32
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def inc32 (x : UInt32) : UInt32 := x + 1

-- A type Lean does not pass in a register.
/--
error: asm_extern: unsupported argument type
  Nat
Supported: UInt8, UInt16, UInt32, UInt64, Bool.
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def incNat (x : Nat) : Nat := x + 1

-- Too many arguments for the argument registers.
/--
error: asm_extern: `AsmExternalTests.Errors.sum7` takes 7 arguments, but only 6 fit in registers
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def sum7 (a b c d e f g : UInt64) : UInt64 := a + b + c + d + e + f + g

-- Not a proof.
/-- error: asm_extern: `AsmExternalTests.Inc.prog` must be a theorem -/
#guard_msgs in
@[asm_extern Inc.prog] def inc1 := Inc.inc_prototype

theorem trivial_spec : True := trivial

-- A theorem about something else.
/--
error: asm_extern: `AsmExternalTests.Errors.trivial_spec` must state `AsmExternal.Implements prog entry f (stack := d)`, but its type is
  True
-/
#guard_msgs in
@[asm_extern trivial_spec] def inc2 := Inc.inc_prototype

/-- warning: declaration uses `sorry` -/
#guard_msgs in
set_option warningAsError false in
theorem sorry_spec : Implements Inc.prog "inc" Inc.inc_prototype := sorry

-- A theorem that is not proved.
/-- error: asm_extern: `AsmExternalTests.Errors.sorry_spec` depends on `sorry` -/
#guard_msgs in
@[asm_extern sorry_spec] def inc3 := Inc.inc_prototype

axiom axiom_spec : Implements Inc.prog "inc" Inc.inc_prototype

-- An axiom.
/-- error: asm_extern: `AsmExternalTests.Errors.axiom_spec` is an axiom -/
#guard_msgs in
@[asm_extern axiom_spec] def inc4 := Inc.inc_prototype

/-- A calling-convention instance that says nothing about the result. -/
abbrev bogus : SysVFn (UInt64 → UInt64) := ⟨fun _ _ _ => True⟩

/-- warning: declaration uses `sorry` -/
#guard_msgs in
set_option warningAsError false in
theorem bogus_spec : @Implements _ bogus Inc.prog "inc" Inc.inc_prototype 0 := sorry

-- A spec using that instance.
/--
error: asm_extern: `AsmExternalTests.Errors.bogus_spec` uses a non-standard calling-convention instance
  bogus
-/
#guard_msgs in
@[asm_extern bogus_spec] def inc5 := Inc.inc_prototype

/-- Compiled code that differs from the program the proof is about. -/
def evilProg : Program := []

@[implemented_by evilProg] def sneakyProg : Program := Inc.prog

theorem sneaky_spec : Implements sneakyProg "inc" Inc.inc_prototype := Inc.inc_spec

-- A spec whose program would evaluate to different assembly.
/--
error: asm_extern: the program in `AsmExternalTests.Errors.sneaky_spec` depends on `AsmExternalTests.Errors.sneakyProg`, whose compiled code may differ from its definition (`@[implemented_by]` or `@[extern]`)
-/
#guard_msgs in
@[asm_extern sneaky_spec] def inc6 := Inc.inc_prototype

end AsmExternalTests.Errors
