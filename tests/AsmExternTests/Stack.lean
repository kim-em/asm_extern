/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.X64.Sep
import all Kraken.Separation
public import AsmExternTests.Inc
import all AsmExternTests.Inc

/-! # The stack budget, and non-vacuity of `Implements`

The budget of `Implements (stack := d)` is part of the statement, and is at most `maxStack = 4096`.
`ImplementsWith d` has no bound, and for a budget as large as the address space its precondition is
unsatisfiable, so it holds for every program and function. The attribute accepts only
`Implements`, with a numeral budget. -/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExtern AsmExternTests
open Std.ExtHashMap

public section

namespace AsmExternTests.Stack

/-- `Inc.prog` computes `Inc.inc.prototype` with any reservation: it never touches the stack
before its `ret`. This is the premise of `Implements.intro`, for every budget. -/
theorem inc_with (d : Nat) [WellFormedLayout Inc.prog] (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec Inc.prog "inc" ra (fun t => SysV.Call d R ra t)
      (fun t s => SysV.Ret d R ra t s ∧ SysVFn.Spec Inc.inc.prototype (entryArgs t) s)
      (by decide) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) [argRegs, Inc.inc.prototype, BitVec.add_comm,
      ← UInt64.toBitVec_inj]

/-! ## Accepted budgets -/

-- The budget defaults to `0`, and is set by name.
example (p : Program) (f : UInt64 → UInt64) : Implements p "f" f = Implements p "f" f 0 := rfl
example (p : Program) (f : UInt64 → UInt64) :
    Implements (stack := 64) p "f" f =
      (64 ≤ maxStack ∧ 0 ≤ maxStackArgs ∧ ImplementsWith 64 0 p "f" f) := rfl

theorem inc_spec64 : Implements (stack := 64) Inc.prog "inc" Inc.inc.prototype :=
  Implements.intro (spec := inc_with 64)

@[asm_extern inc_spec64] def inc64 := Inc.inc.prototype

-- The largest budget, one guard page.
theorem inc_spec4096 : Implements (stack := 4096) Inc.prog "inc" Inc.inc.prototype :=
  Implements.intro (spec := inc_with 4096)

@[asm_extern inc_spec4096] def inc4096 := Inc.inc.prototype

-- A raw literal is also a numeral.
theorem inc_spec128 : Implements Inc.prog "inc" Inc.inc.prototype (nat_lit 128) :=
  Implements.intro (spec := inc_with _)

@[asm_extern inc_spec128] def inc128 := Inc.inc.prototype

/-! ## Rejected budgets -/

/-- With `2^64` bytes of reservation, the reservation covers every address, including the return
slot that `Call` also asks for, so no state satisfies `Call`. -/
theorem call_unsat {R : Mem 64 → Prop} {ra : Int64} {t : MachineData} :
    ¬ SysV.Call (2 ^ 64) R ra t := by
  rintro ⟨-, -, a, b, -, hd, ha, c, e, hce, -, ⟨bs, hl, hc⟩, -⟩
  have h1 : t.regs.rsp.toBitVec ∈ a := by
    rw [← ha, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have h2 : t.regs.rsp.toBitVec ∈ c := by
    rw [← hc, mem_At_iff]; exact ⟨0, by simp [hl], by simp⟩
  have h3 : t.regs.rsp.toBitVec ∈ b := by
    rw [← hce, union_eq]; exact mem_union_of_left h2
  have : t.regs.rsp.toBitVec ∈ a.inter b := by rw [inter_eq, mem_inter_iff]; exact ⟨h1, h3⟩
  rw [hd] at this
  exact not_mem_empty this

/-- So `ImplementsWith (2^64)` holds for a function that the program does not compute. -/
theorem plusTwo.spec :
    ImplementsWith (2 ^ 64) 0 Inc.prog "inc" (fun x : UInt64 => x + 2) :=
  ⟨by decide, fun _ _ _ _ _ t ht => (call_unsat ht).elim⟩

-- Fixture 1a: only `Implements` is accepted.
/--
error: asm_extern: `AsmExternTests.Stack.plusTwo.spec` must state `AsmExtern.Implements prog entry f (stack := d)`, or `AsmExtern.ImplementsInPlace prog entry fb [] f (stack := d)` for an in-place routine, but its type is
  ImplementsWith (2 ^ 64) 0 Inc.prog "inc" fun x => x + 2
-/
#guard_msgs in
@[asm_extern plusTwo.spec] def plusTwo (x : UInt64) : UInt64 := x + 2

-- Fixture 1b: `Implements` itself bounds the budget.
/--
error: could not synthesize default value for parameter 'hd' using tactics
---
error: Tactic `decide` proved that the proposition
  4104 ≤ maxStack
is false
-/
#guard_msgs in
theorem inc_spec4104 : Implements (stack := 4104) Inc.prog "inc" Inc.inc.prototype :=
  Implements.intro (spec := inc_with 4104)

-- Fixture 1c: the budget must be a numeral.
def n : Nat := 64

theorem inc_spec_n : Implements (stack := n) Inc.prog "inc" Inc.inc.prototype :=
  Implements.intro (spec := inc_with _)

/--
error: asm_extern: the stack budget in `AsmExternTests.Stack.inc_spec_n` must be a numeral, but it is
  n
-/
#guard_msgs in
@[asm_extern inc_spec_n] def inc_n := Inc.inc.prototype

-- Fixture 1d: a numeral elaborated with a non-standard `OfNat Nat` instance (this one makes `64`
-- denote `0`).
section
local instance zeroInst : OfNat Nat 64 := ⟨0⟩

theorem inc_spec_zero : Implements (stack := 64) Inc.prog "inc" Inc.inc.prototype :=
  Implements.intro (spec := inc_with _)
end

/--
error: asm_extern: the stack budget in `AsmExternTests.Stack.inc_spec_zero` must be a numeral, but `64` is elaborated with the instance
  zeroInst
rather than `instOfNatNat 64`
-/
#guard_msgs in
@[asm_extern inc_spec_zero] def inc_zero := Inc.inc.prototype

-- A budget above `maxStack` (only reachable from an unproved statement).
axiom inc_big.spec : Implements (stack := 4104) Inc.prog "inc" Inc.inc.prototype

/--
error: asm_extern: the stack budget in `AsmExternTests.Stack.inc_big.spec` is 4104 bytes, but at most 4096 bytes (one guard page) are supported
-/
#guard_msgs in
@[asm_extern inc_big.spec] def inc_big := Inc.inc.prototype

/-! ## Non-vacuity

Each accepted example in this file and `Inc` yields an actual run of the model, through the layout
`mkLayout` builds from `layoutOk`, checked by `decide`. -/

example (ra : Int64) := Implements.exists_run Inc.inc.spec (by decide) ra
example (ra : Int64) := Implements.exists_run inc_spec64 (by decide) ra
example (ra : Int64) := Implements.exists_run inc_spec128 (by decide) ra
example (ra : Int64) := Implements.exists_run inc_spec4096 (by decide) ra

end AsmExternTests.Stack
