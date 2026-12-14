/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Spec
import all Kraken.Separation

/-!
# `Implements` is not vacuous

`SysV.Call d R ra` is satisfiable for every budget `d ≤ maxStack`: `call_satisfiable` exhibits a
state for the empty frame, and `call_satisfiable_frame` keeps any registers and any frame placed
away from the return slot and the reservation. With a well-formed layout of the program,
`Implements.exists_run` then turns a proof of `Implements` into an actual run of the model, from an
entry state to a state at the return address that satisfies the postcondition.

These say nothing about real calls: that a call from compiled Lean code produces a state
satisfying `SysV.Call` is part of the trusted base.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open Std.ExtHashMap

universe u

@[expose] public section

namespace AsmExternal

/-- A concrete entry state: `rsp = 0x10008`, the return address at `rsp`, `d` zero bytes below. -/
def entryState (d : Nat) (ra : Int64) : MachineData :=
  { regs := { rsp := 0x10008 }, df := false,
    dmem := (List.replicate d (0 : UInt8) ++ Int.toBytes 8 ra.toBitVec.toInt).At
      ((0x10008 : BitVec 64) - .ofNat 64 d) }

/-- The return slot and a reservation of `d ≤ 2^64 - 8` bytes, as one list of bytes starting at
`rsp - d`, satisfy `RetCell ra rsp ⋆ Reserve d rsp`. -/
private theorem retCell_reserve (d : Nat) (hd : d + 8 ≤ 2 ^ 64) (ra : Int64) (rsp : BitVec 64) :
    (Eq ((List.replicate d (0 : UInt8) ++ Int.toBytes 8 ra.toBitVec.toInt).At (rsp - .ofNat 64 d)) :
      Mem 64 → Prop) =
      Eq ((List.replicate d (0 : UInt8)).At (rsp - .ofNat 64 d)) ⋆
        Eq ((Int.toBytes 8 ra.toBitVec.toInt).At rsp) := by
  rw [Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]; omega)]
  simp only [List.length_replicate, BitVec.sub_add_cancel]

/-- **Non-vacuity of the call precondition.** For every budget `d ≤ 128` and return address,
some machine state satisfies `SysV.Call d emp ra`. -/
theorem call_satisfiable (d : Nat) (hd : d ≤ maxStack) (ra : Int64) :
    ∃ t : MachineData, SysV.Call d emp ra t := by
  refine ⟨entryState d ra, ?_, rfl, ?_⟩
  · simp [entryState, EntryAligned]
  · simp only [entryState, sep_emp]
    rw [sep_comm]
    have h2 := retCell_reserve d (by unfold maxStack at hd; omega) ra 0x10008
    have h3 : (Eq ((List.replicate d (0 : UInt8) ++ Int.toBytes 8 ra.toBitVec.toInt).At
        ((0x10008 : BitVec 64) - .ofNat 64 d))) ((List.replicate d (0 : UInt8) ++
        Int.toBytes 8 ra.toBitVec.toInt).At ((0x10008 : BitVec 64) - .ofNat 64 d)) := rfl
    rw [h2] at h3
    exact Owned.intro h3 (by simp)

/-- **Non-vacuity, for every caller.** Any registers with an entry-aligned `rsp`, and any frame `m`
disjoint from the return slot `[rsp, rsp + 8)` and the reservation `[rsp - d, rsp)`, are part of
a state satisfying `SysV.Call d (Eq m) ra`. Any `R` with `R m` follows by monotonicity of `⋆`.

The bound `d ≤ maxStack` is not needed here: `hlo` and `hhi` already place the reservation and the
return slot inside the address space. -/
theorem call_satisfiable_frame (d : Nat) (ra : Int64)
    (regs : Reg64s) (m : Mem 64)
    (halign : regs.rsp.toNat % 16 = 8) (hlo : d ≤ regs.rsp.toNat)
    (hhi : regs.rsp.toNat + 8 ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, a ∈ m →
      a.toNat < regs.rsp.toNat - d ∨ regs.rsp.toNat + 8 ≤ a.toNat) :
    ∃ t : MachineData, t.regs = regs ∧ SysV.Call d (Eq m) ra t := by
  let rsp := regs.rsp.toBitVec
  let bs := List.replicate d (0 : UInt8) ++ Int.toBytes 8 ra.toBitVec.toInt
  let A : Mem 64 := bs.At (rsp - .ofNat 64 d)
  have hA : (A.inter m) = ∅ := by
    rw [eq_empty_iff_forall_not_mem]
    intro k hk
    rw [inter_eq, mem_inter_iff, mem_At_iff] at hk
    obtain ⟨⟨i, hi, rfl⟩, hm⟩ := hk
    have hlen : bs.length = d + 8 := by simp [bs, Int.toBytes_length]
    rw [hlen] at hi
    have hrsp : rsp.toNat = regs.rsp.toNat := rfl
    have hk : (rsp - BitVec.ofNat 64 d + BitVec.ofNat 64 i).toNat = regs.rsp.toNat - d + i := by
      rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hrsp]
      have : d < 2 ^ 64 := by omega
      have : i < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
      rw [show 2 ^ 64 - d + regs.rsp.toNat = (regs.rsp.toNat - d) + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : regs.rsp.toNat - d < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by omega)
    have := hdisj _ hm
    omega
  refine ⟨{ regs := regs, df := false, dmem := A.union m }, rfl, halign, rfl, ?_⟩
  have h1 : (Eq A ⋆ Eq m) (A.union m) := by unfold sep; exact ⟨A, m, rfl, hA, rfl, rfl⟩
  rw [retCell_reserve d (by omega) ra rsp, sep_assoc, sep_comm_l] at h1
  exact sep_mono (fun _ h => h) (fun _ h => Owned.intro h (by simp)) h1

/-- **Non-vacuity, assembled.** Given a well-formed layout, a proof of `Implements` yields an
actual entry state from which every execution reaches the return address, in a state that
satisfies the postcondition. In particular `Implements` cannot hold for a program that never
returns. -/
theorem Implements.exists_run {α : Sort u} [SysVFn α] {prog : Program} {entry : Kraken.Label}
    {f : α} {d : Nat} (h : Implements prog entry f d) (L : WellFormedLayout prog) (ra : Int64) :
    ∃ (hm : entry ∈ Kraken.Program.labels prog) (t : MachineData), SysV.Call d emp ra t ∧
      Eventually (step1 prog.toExecutable)
        (fun st => st.pc = ra ∧ SysV.Ret d emp ra t st.data ∧
          SysVFn.Spec f (argRegs t) st.data.regs.rax)
        ⟨t, (prog.toExecutable.labels.label? entry).get (Kraken.label?_isSome_of_mem hm)⟩ := by
  obtain ⟨hd, hm, hspec⟩ := h
  obtain ⟨t, ht⟩ := call_satisfiable d hd ra
  exact ⟨hm, t, ht, hspec emp ra t ht⟩

end AsmExternal
