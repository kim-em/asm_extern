/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.CertifiedFloat
import all Kraken.Separation

/-!
# Non-vacuity of the float statement

`ImplementsFloat.exists_run` (`docs/floats.md` §8): in the layout `mkFloatLayout`, whose data
starts at `2^32`, the state with `rsp = 2^32 - 8` and memory holding the `d`-byte reservation, the
return address and the constants, as one contiguous list of bytes at `rsp - d`, satisfies the call
precondition with the empty frame. So a proof of `ImplementsFloat` is about at least one
execution, which returns.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open Std.ExtHashMap

@[expose] public section

namespace AsmExternal

/-- The entry state of `ImplementsFloat.exists_run`: `rsp = 2^32 - 8`, and at `rsp - d` the `d`
zero bytes of the reservation, the return address, and the program's data bytes. -/
def floatEntryState (p : Program) (d : Nat) (ra : Int64) : MachineData :=
  { regs := { rsp := 0xfffffff8 }, df := false,
    dmem := (List.replicate d (0 : UInt8) ++ Int.toBytes 8 ra.toBitVec.toInt ++ dataBytes p).At
      ((0xfffffff8 : BitVec 64) - .ofNat 64 d) }

/-- The precondition `SysV.Call d (Consts p ⋆ emp) ra` is satisfiable in the layout `mkFloatLayout`
for every budget `d ≤ 128`. -/
theorem floatCall_satisfiable (p : Program) (hl : floatLayoutOk p = true) (d : Nat)
    (hd : d ≤ maxStack) (ra : Int64) :
    SysV.Call d (@Consts p (mkFloatLayout p hl) ⋆ emp) ra (floatEntryState p d ra) := by
  have hlen : p.length + (dataBytes p).length < 2 ^ 32 := by
    simp only [floatLayoutOk, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact hl.1.2
  unfold maxStack at hd
  refine ⟨by simp [floatEntryState, EntryAligned], rfl, ?_⟩
  simp only [floatEntryState, sep_emp]
  have hb : (8 : Nat) = (Int.toBytes 8 ra.toBitVec.toInt).length := by simp [Int.toBytes_length]
  have h1 := Mem.At_append_sep (List.replicate d (0 : UInt8) ++ Int.toBytes 8 ra.toBitVec.toInt)
    (dataBytes p) ((0xfffffff8 : BitVec 64) - .ofNat 64 d)
    (by simp [Int.toBytes_length]; omega)
  have h2 := Mem.At_append_sep (List.replicate d (0 : UInt8)) (Int.toBytes 8 ra.toBitVec.toInt)
    ((0xfffffff8 : BitVec 64) - .ofNat 64 d) (by simp [Int.toBytes_length]; omega)
  simp only [List.length_append, List.length_replicate, Int.toBytes_length,
    BitVec.sub_add_cancel] at h1 h2
  have h3 : (0xfffffff8 : BitVec 64) - BitVec.ofNat 64 d + BitVec.ofNat 64 (d + 8) =
      ((@Kraken.Program.toExecutable _ _ p (mkFloatLayout p hl).toLayout).addrOf
        (dataIdx p)).toBitVec := by
    rw [mkFloatLayout_addrOf_dataIdx]
    show _ = BitVec.ofNat 64 (2 ^ 32)
    bv_omega
  rw [h3] at h1
  have hm : (Eq ((List.replicate d (0 : UInt8) ++ Int.toBytes 8 ra.toBitVec.toInt ++
      dataBytes p).At ((0xfffffff8 : BitVec 64) - .ofNat 64 d)))
      ((List.replicate d (0 : UInt8) ++ Int.toBytes 8 ra.toBitVec.toInt ++
      dataBytes p).At ((0xfffffff8 : BitVec 64) - .ofNat 64 d)) := rfl
  rw [h1, h2, sep_assoc, sep_comm_l] at hm
  exact sep_mono (fun _ h => h) (fun _ h => Owned.intro
    (sep_mono (fun _ h => h) (fun _ h => h.symm) h) (by simp)) hm

/-- **Non-vacuity of the float statement.** A proof of `ImplementsFloat`, for a program meeting
`floatLayoutOk`, yields a well-formed layout and an entry state satisfying the call precondition
(with the empty frame), from which every execution reaches the return address in a state
satisfying the postcondition. -/
theorem ImplementsFloat.exists_run {α : Type} [SysVFnF α] {prog : Program} {entry : Kraken.Label}
    {f : α} {d : Nat} (h : ImplementsFloat prog entry f d) (hl : floatLayoutOk prog = true)
    (ra : Int64) :
    ∃ (_ : WellFormedLayout prog) (hm : entry ∈ Kraken.Program.labels prog) (t : MachineData),
      SysV.Call d (Consts prog ⋆ emp) ra t ∧
      Eventually (step1 prog.toExecutable)
        (fun st => st.pc = ra ∧ SysV.Ret d (Consts prog ⋆ emp) ra t st.data ∧
          SysVFnF.Spec f (entryArgs t) st.data)
        ⟨t, (prog.toExecutable.labels.label? entry).get (Kraken.label?_isSome_of_mem hm)⟩ := by
  obtain ⟨hd, hm, hspec⟩ := h
  letI := mkFloatLayout prog hl
  have ht := floatCall_satisfiable prog hl d hd ra
  exact ⟨mkFloatLayout prog hl, hm, _, ht, hspec emp ra _ ht⟩

/-- Non-vacuity of the certificate. -/
theorem CertifiedFloat.exists_run {α : Type} [SysVFnF α] {lit : Program} {entry : Kraken.Label}
    {f : α} {stack : Nat} (c : CertifiedFloat lit entry f stack) (ra : Int64) :
    ∃ (_ : WellFormedLayout lit) (hm : entry ∈ Kraken.Program.labels lit) (t : MachineData),
      SysV.Call stack (Consts lit ⋆ emp) ra t ∧
      Eventually (step1 lit.toExecutable)
        (fun st => st.pc = ra ∧ SysV.Ret stack (Consts lit ⋆ emp) ra t st.data ∧
          SysVFnF.Spec f (entryArgs t) st.data)
        ⟨t, (lit.toExecutable.labels.label? entry).get (Kraken.label?_isSome_of_mem hm)⟩ :=
  c.implements.exists_run c.layout ra

end AsmExternal
