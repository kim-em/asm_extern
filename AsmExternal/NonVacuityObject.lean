/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.NonVacuityFloat
public import AsmExternal.ABI.Object
import all Kraken.Separation
import all Kraken.Mem

/-!
# Non-vacuity of the float statement with a borrowed `ByteArray`

`ImplementsFloat.exists_run_byteArray` (`docs/objects.md` §5): for a signature whose first
argument is a borrowed `ByteArray`, the entry state of `ImplementsFloat.exists_run` with `rdi`
pointing at `2^33` and an empty `ByteArray`'s footprint there (its eight `m_size` bytes at
`2^33 + 8`) satisfies the call precondition, with that footprint as the frame. So the object
precondition is satisfiable, and a proof of `ImplementsFloat` is about at least one execution.

The run itself is `ImplementsFloat.eventually_obj`, for any object type with a value whose
footprint at `2^33` is a memory `O` at or above `2^33` (`ObjMemAbove`): for the empty
`ByteArray` and the empty `FloatArray` (`leanFloatArray_empty`) the eight bytes above, for the
empty `String` `emptyStringMem` (`m_size = 1`, `m_length = 0`, `leanString_empty`); an empty
`Array` has the footprint of the empty `ByteArray` (`leanArray_empty`).
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open Std.ExtHashMap

universe u

@[expose] public section

namespace AsmExternal

/-- The address of the object of `ImplementsFloat.exists_run_byteArray`. -/
def objAddr : BitVec 64 := .ofNat 64 (2 ^ 33)

/-- The footprint of an empty `ByteArray` at `objAddr`: `m_size = 0`. -/
def emptyObjMem : Mem 64 := (Int.toBytes 8 0).At (objAddr + 8)

theorem leanByteArray_empty : leanByteArray objAddr [] emptyObjMem := by
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨emp, ?_⟩, ⟨Eq emptyObjMem, ?_⟩⟩
  · rw [sep_emp]; rfl
  · have : ([] : List UInt8).At (objAddr + 24) = ∅ := by simp [List.At]
    have he : (Eq (∅ : Mem 64)) = emp := funext fun _ => propext ⟨fun h => h.symm, fun h => h.symm⟩
    rw [this, he, emp_sep]

/-- An object memory at or above `objAddr`, where `floatEntryState` has nothing. -/
def ObjMemAbove (O : Mem 64) : Prop := ∀ a ∈ O, 2 ^ 33 ≤ a.toNat

theorem emptyObjMem_above : ObjMemAbove emptyObjMem := by
  intro a ha
  simp only [emptyObjMem, objAddr, mem_At_iff, Int.toBytes_length] at ha
  obtain ⟨i, hi, rfl⟩ := ha
  bv_omega

/-- The entry state, with `rdi = objAddr` and the object's footprint `O` added (by default that
of an empty array). -/
def objEntryState (p : Program) (d k : Nat) (ra : Int64) (O : Mem 64 := emptyObjMem) :
    MachineData :=
  let t := floatEntryState p d k ra
  { t with regs := { t.regs with rdi := .ofNat (2 ^ 33) }, dmem := t.dmem.union O }

theorem floatEntryState_lt (p : Program) (hl : floatLayoutOk p = true) (d k : Nat)
    (hd : d ≤ maxStack) (hk : k ≤ maxStackArgs) (ra : Int64) (a : BitVec 64)
    (ha : a ∈ (floatEntryState p d k ra).dmem) : a.toNat < 2 ^ 33 := by
  have hlen : p.length + (dataBytes p).length < 2 ^ 32 := by
    simp only [floatLayoutOk, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact hl.1.2
  unfold maxStack at hd
  unfold maxStackArgs at hk
  have hpad : argPad k ≤ 8 := by unfold argPad; omega
  simp only [floatEntryState, union_eq, mem_union_iff, mem_At_iff] at ha
  rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have hsb : (stackBytes (List.replicate k (0 : UInt64))).length = 8 * k := by simp
    simp only [List.length_append, List.length_replicate, Int.toBytes_length, hsb] at hi
    generalize hx : 8 * k + argPad k = x at *
    have : x ≤ 136 := by omega
    bv_omega
  · bv_omega

theorem floatEntryState_disjoint (p : Program) (hl : floatLayoutOk p = true) (d k : Nat)
    (hd : d ≤ maxStack) (hk : k ≤ maxStackArgs) (ra : Int64) {O : Mem 64}
    (hO : ObjMemAbove O) : (floatEntryState p d k ra).dmem.inter O = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro a
  rw [inter_eq, mem_inter_iff]; rintro ⟨h1, h2⟩
  have := floatEntryState_lt p hl d k hd hk ra a h1
  have := hO a h2
  omega

/-- A memory `m` satisfying `P`, with the disjoint memory `O` added, satisfies `P ⋆ Eq O`. -/
theorem sep_union_of_disjoint {P : Mem 64 → Prop} {m O : Mem 64} (h : P m)
    (hd : m.inter O = ∅) : (m.union O) =⋆ P ⋆ Eq O :=
  ⟨m, O, rfl, hd, h, rfl⟩

theorem objCall_satisfiable (p : Program) (hl : floatLayoutOk p = true) (d k : Nat)
    (hd : d ≤ maxStack) (hk : k ≤ maxStackArgs) (ra : Int64) {O : Mem 64}
    (hO : ObjMemAbove O) :
    SysV.Call d (@Consts p (mkFloatLayout p hl) ⋆
      (StackArgs (List.replicate k 0) (objEntryState p d k ra O).regs.rsp.toBitVec ⋆
        Eq O)) ra (objEntryState p d k ra O) := by
  have ht := floatCall_satisfiable p hl d k hd hk ra
  refine ⟨ht.1, ht.2.1, ?_⟩
  have h := sep_union_of_disjoint ht.2.2 (floatEntryState_disjoint p hl d k hd hk ra hO)
  simp only [sep_emp, sep_assoc] at h
  exact h

/-- The call precondition of a signature whose first argument is a borrowed object holds at
`objEntryState`, with the frame `Eq O`, for an object type with a value `x0` whose footprint at
`objAddr` is `O`. -/
theorem objCall_pre {α : Type} {β : Sort u} [SysVObj α] [SysVFnF β] (x0 : α) {O : Mem 64}
    (hx0 : SysVObj.At objAddr x0 O) (hO : ObjMemAbove O) (p : Program)
    (hl : floatLayoutOk p = true)
    (d k : Nat) (hd : d ≤ maxStack) (hk : k ≤ maxStackArgs) (ra : Int64)
    (hpre : ∀ a m, SysVFnF.Pre β a m) :
    SysV.Call d (@Consts p (mkFloatLayout p hl) ⋆
      (StackArgs (List.replicate k 0) (objEntryState p d k ra O).regs.rsp.toBitVec ⋆
        WithPre (Eq O) (SysVFnF.Pre (α → β)
          (entryArgs (objEntryState p d k ra O) (List.replicate k 0))))) ra
      (objEntryState p d k ra O) := by
  have ht := objCall_satisfiable p hl d k hd hk ra hO
  refine ⟨ht.1, ht.2.1, ?_⟩
  refine sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun m hm => ⟨hm, ?_⟩) h) h) h) ht.2.2
  subst hm
  exact ⟨⟨x0, hx0⟩, hpre _ _⟩

/-- A proof of `ImplementsFloat` for a signature whose first argument is a borrowed object gives
an execution from `objEntryState`, in the layout `mkFloatLayout`. -/
theorem ImplementsFloat.eventually_obj {α : Type} {β : Sort u} [SysVObj α] [SysVFnF β] (x0 : α)
    {O : Mem 64} (hx0 : SysVObj.At objAddr x0 O) (hO : ObjMemAbove O) {prog : Program}
    {entry : Kraken.Label} {f : α → β} {d k : Nat} (h : ImplementsFloat prog entry f d k)
    (hl : floatLayoutOk prog = true) (ra : Int64)
    (hpre : ∀ a m, SysVFnF.Pre β a m := by intros; trivial) :
    ∃ hm : entry ∈ Kraken.Program.labels prog,
      Eventually (step1 (@Kraken.Program.toExecutable _ _ prog (mkFloatLayout prog hl).toLayout))
        (fun st => st.pc = ra ∧
          SysV.Ret d (@Consts prog (mkFloatLayout prog hl) ⋆ (StackArgs (List.replicate k 0)
            (objEntryState prog d k ra O).regs.rsp.toBitVec ⋆ Eq O)) ra
            (objEntryState prog d k ra O) st.data ∧
          SysVFnF.Spec f (entryArgs (objEntryState prog d k ra O) (List.replicate k 0)) st.data)
        ⟨objEntryState prog d k ra O,
          ((@Kraken.Program.toExecutable _ _ prog (mkFloatLayout prog hl).toLayout).labels.label?
            entry).get (@Kraken.label?_isSome_of_mem _ _ _ (mkFloatLayout prog hl).toLayout _ hm)⟩ := by
  obtain ⟨hd, hk, hm, hspec⟩ := h
  letI := mkFloatLayout prog hl
  exact ⟨hm, hspec (Eq O) ra (List.replicate k 0) (by simp) _
    (objCall_pre x0 hx0 hO prog hl d k hd hk ra hpre)⟩

theorem leanFloatArray_empty : leanFloatArray objAddr [] emptyObjMem :=
  ⟨⟨by decide, by decide, by decide⟩, leanByteArray_empty.2.1, [], rfl, leanByteArray_empty.2.2⟩

/-- An empty `Array` of any element type has the footprint of an empty `ByteArray`. -/
theorem leanArray_empty {α : Type} [SysVBoxed α] : leanArray objAddr ([] : List α) emptyObjMem :=
  ⟨leanFloatArray_empty.1, leanByteArray_empty.2.1, [], rfl, leanByteArray_empty.2.2,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- The footprint of the empty `String` at `objAddr`: `m_size = 1` (the NUL alone) at
`objAddr + 8` and `m_length = 0` at `objAddr + 24`. -/
def emptyStringMem : Mem 64 :=
  ((Int.toBytes 8 1).At (objAddr + 8)).union ((Int.toBytes 8 0).At (objAddr + 24))

theorem emptyStringMem_above : ObjMemAbove emptyStringMem := by
  intro a ha
  simp only [emptyStringMem, objAddr, union_eq, mem_union_iff, mem_At_iff,
    Int.toBytes_length] at ha
  rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> bv_omega

theorem leanString_empty : leanString objAddr "" emptyStringMem := by
  have hd :
      ((Int.toBytes 8 1).At (objAddr + 8)).inter ((Int.toBytes 8 0).At (objAddr + 24)) = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro a
    rw [inter_eq, mem_inter_iff]
    simp only [objAddr, mem_At_iff, Int.toBytes_length]
    rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, h⟩⟩
    bv_omega
  have h := sep_union_of_disjoint (P := Eq ((Int.toBytes 8 1).At (objAddr + 8))) rfl hd
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨_, h⟩,
    ⟨Eq ((Int.toBytes 8 1).At (objAddr + 8)), ?_⟩, ⟨Eq emptyStringMem, ?_⟩⟩
  · rw [sep_comm] at h; exact h
  · have : ("".toByteArray.data.toList : List UInt8).At (objAddr + 32) = ∅ := by
      simp [List.At]
    have he : (Eq (∅ : Mem 64)) = emp := funext fun _ => propext ⟨fun h => h.symm, fun h => h.symm⟩
    rw [this, he, emp_sep]

/-- **Non-vacuity of the float statement with a borrowed `ByteArray`.** A proof of
`ImplementsFloat` for a signature whose first argument is a borrowed `ByteArray` (and whose other
arguments require nothing of memory, `hpre`), for a program meeting `floatLayoutOk`, yields a
well-formed layout, `k` stack argument words, a memory `O` holding the footprint of an empty
`ByteArray` at the address in `rdi`, and an entry state satisfying the call precondition with
the frame `O`, from which every execution reaches the return address in a state satisfying the
postcondition. -/
theorem ImplementsFloat.exists_run_byteArray {β : Sort u} [SysVFnF β] {prog : Program}
    {entry : Kraken.Label} {f : ByteArray → β} {d k : Nat} (h : ImplementsFloat prog entry f d k)
    (hl : floatLayoutOk prog = true) (ra : Int64)
    (hpre : ∀ a m, SysVFnF.Pre β a m := by intros; trivial) :
    ∃ (_ : WellFormedLayout prog) (hm : entry ∈ Kraken.Program.labels prog) (t : MachineData)
      (sa : List UInt64) (O : Mem 64), sa.length = k ∧
      leanByteArray t.regs.rdi.toBitVec ByteArray.empty.data.toList O ∧
      SysV.Call d (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ Eq O)) ra t ∧
      Eventually (step1 prog.toExecutable)
        (fun st => st.pc = ra ∧
          SysV.Ret d (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ Eq O)) ra t st.data ∧
          SysVFnF.Spec f (entryArgs t sa) st.data)
        ⟨t, (prog.toExecutable.labels.label? entry).get (Kraken.label?_isSome_of_mem hm)⟩ := by
  obtain ⟨hm, hev⟩ :=
    ImplementsFloat.eventually_obj ByteArray.empty leanByteArray_empty emptyObjMem_above h hl ra hpre
  have hd := h.1
  have hk := h.2.1
  exact ⟨mkFloatLayout prog hl, hm, _, _, _, by simp, leanByteArray_empty,
    objCall_satisfiable prog hl _ _ hd hk ra emptyObjMem_above, hev⟩

end AsmExternal
