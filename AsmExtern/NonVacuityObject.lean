/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.NonVacuity
public import AsmExtern.ABI.Object
import all Kraken.Separation
import all Kraken.Mem

/-!
# Non-vacuity of the float statement with a borrowed `ByteArray`

`Implements.exists_run_byteArray`: for a signature whose first
argument is a borrowed `ByteArray`, the entry state of `Implements.exists_run` with `rdi`
pointing at `2^33` and an empty `ByteArray`'s footprint there (its eight `m_size` bytes at
`2^33 + 8`) satisfies the call precondition, with that footprint as the frame. So the object
precondition is satisfiable, and a proof of `Implements` is about at least one execution.

The run itself is `Implements.eventually_obj`, for any object type with a value whose
footprint at `2^33` is a memory `O` at or above `2^33` (`ObjMemAbove`): for the empty
`ByteArray` (`byteArray_empty`) and the empty `FloatArray` (`floatArray_empty`) the eight bytes
above, for the empty `String` `emptyStringMem` (`m_size = 1`, `m_length = 0`, `string_empty`); an
empty `Array` has the footprint of the empty `ByteArray` (`array_empty`). Each is seen by
`memReader O` as a one-object heap (`EncodesView`): the memory holds the object's footprint, and
nothing of its header.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open Std.ExtHashMap
open LeanFFI (BytesAt ByteReader EncodesView FootAt HeapListOK IsByteArray LeanRepr Obj
  ObjHdr encodesView_ofList_iff leBytes)

universe u

@[expose] public section

namespace AsmExtern

/-- The address of the object of `Implements.exists_run_byteArray`. -/
def objAddr : BitVec 64 := .ofNat 64 (2 ^ 33)

/-- The footprint of an empty `ByteArray` at `objAddr`: `m_size = 0`. -/
def emptyObjMem : Mem 64 := (Int.toBytes 8 0).At (objAddr + 8)

/-- The memory `bs.At a` is the bytes at `a`, alone. -/
theorem sep_self (bs : List UInt8) (a : BitVec 64) : (bs.At a) =⋆ Eq (bs.At a) ⋆ emp := by
  rw [sep_emp]

/-- The eight bytes of a word of `emptyObjMem`. -/
theorem emptyObjMem_size : BytesAt (memReader emptyObjMem) (2 ^ 33 + 8) (leBytes 8 0) := by
  rw [leBytes_eq_toBytes]
  exact bytesAt_of_sep (sep_self _ _) (by decide)

/-- A finite heap that passes `leanffi_core`'s checks, and whose objects' footprints the reader
holds, is seen by it. -/
theorem encodesView_ofList {l : List (Nat × Obj)} {view : ByteReader} {roots : Nat → Prop}
    (hnd : (l.map (·.1)).Nodup) (hok : HeapListOK l) (hf : ∀ q ∈ l, FootAt view q.1 q.2) :
    EncodesView (.ofList l) roots view :=
  (encodesView_ofList_iff hnd roots view).mpr ⟨hok, fun q hq _ => hf q hq⟩

/-- A one-object heap whose object's footprint the reader holds is seen by it. -/
theorem encodesView_single {p : Nat} {o : Obj} {view : ByteReader} {roots : Nat → Prop}
    (hok : HeapListOK [(p, o)]) (hf : FootAt view p o) :
    EncodesView (.ofList [(p, o)]) roots view :=
  encodesView_ofList (by simp) hok (by simpa using hf)

theorem byteArray_empty : SysVObj.At objAddr ByteArray.empty emptyObjMem :=
  IsByteArray.ofView (by decide) (emptyObjMem_size) (by intro i h; simp at h)

/-- An object memory at or above `objAddr`, where `entryState` has nothing. -/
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
  let t := entryState p d k ra
  { t with regs := { t.regs with rdi := .ofNat (2 ^ 33) }, dmem := t.dmem.union O }

theorem entryState_lt (p : Program) (hl : layoutOk p = true) (d k : Nat)
    (hd : d ≤ maxStack) (hk : k ≤ maxStackArgs) (ra : Int64) (a : BitVec 64)
    (ha : a ∈ (entryState p d k ra).dmem) : a.toNat < 2 ^ 33 := by
  have hlen : p.length + (dataBytes p).length < 2 ^ 32 := by
    simp only [layoutOk, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact hl.1.2
  unfold maxStack at hd
  unfold maxStackArgs at hk
  have hpad : argPad k ≤ 8 := by unfold argPad; lia
  simp only [entryState, union_eq, mem_union_iff, mem_At_iff] at ha
  rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have hsb : (stackBytes (List.replicate k (0 : UInt64))).length = 8 * k := by simp
    simp only [List.length_append, List.length_replicate, Int.toBytes_length, hsb] at hi
    generalize hx : 8 * k + argPad k = x at *
    have : x ≤ 136 := by lia
    bv_omega
  · bv_omega

theorem entryState_disjoint (p : Program) (hl : layoutOk p = true) (d k : Nat)
    (hd : d ≤ maxStack) (hk : k ≤ maxStackArgs) (ra : Int64) {O : Mem 64}
    (hO : ObjMemAbove O) : (entryState p d k ra).dmem.inter O = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro a
  rw [inter_eq, mem_inter_iff]; rintro ⟨h1, h2⟩
  have := entryState_lt p hl d k hd hk ra a h1
  have := hO a h2
  lia

/-- A memory `m` satisfying `P`, with the disjoint memory `O` added, satisfies `P ⋆ Eq O`. -/
theorem sep_union_of_disjoint {P : Mem 64 → Prop} {m O : Mem 64} (h : P m)
    (hd : m.inter O = ∅) : (m.union O) =⋆ P ⋆ Eq O :=
  ⟨m, O, rfl, hd, h, rfl⟩

theorem objCall_satisfiable (p : Program) (hl : layoutOk p = true) (d k : Nat)
    (hd : d ≤ maxStack) (hk : k ≤ maxStackArgs) (ra : Int64) {O : Mem 64}
    (hO : ObjMemAbove O) :
    SysV.Call d (@Consts p (mkLayout p hl) ⋆
      (StackArgs (List.replicate k 0) (objEntryState p d k ra O).regs.rsp.toBitVec ⋆
        Eq O)) ra (objEntryState p d k ra O) := by
  have ht := call_satisfiable p hl d k hd hk ra
  refine ⟨ht.1, ht.2.1, ?_⟩
  have h := sep_union_of_disjoint ht.2.2 (entryState_disjoint p hl d k hd hk ra hO)
  simp only [sep_emp, sep_assoc] at h
  exact h

/-- The call precondition of a signature whose first argument is a borrowed object holds at
`objEntryState`, with the frame `Eq O`, for an object type with a value `x0` whose footprint at
`objAddr` is `O`. -/
theorem objCall_pre {α : Type} {β : Sort u} [SysVObj α] [SysVFn β] (x0 : α) {O : Mem 64}
    (hx0 : SysVObj.At objAddr x0 O) (hO : ObjMemAbove O) (p : Program)
    (hl : layoutOk p = true)
    (d k : Nat) (hd : d ≤ maxStack) (hk : k ≤ maxStackArgs) (ra : Int64)
    (hpre : ∀ a m, SysVFn.Pre β a m) :
    SysV.Call d (@Consts p (mkLayout p hl) ⋆
      (StackArgs (List.replicate k 0) (objEntryState p d k ra O).regs.rsp.toBitVec ⋆
        WithPre (Eq O) (SysVFn.Pre (α → β)
          (entryArgs (objEntryState p d k ra O) (List.replicate k 0))))) ra
      (objEntryState p d k ra O) := by
  have ht := objCall_satisfiable p hl d k hd hk ra hO
  refine ⟨ht.1, ht.2.1, ?_⟩
  refine sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun m hm => ⟨hm, ?_⟩) h) h) h) ht.2.2
  subst hm
  exact ⟨⟨x0, hx0⟩, hpre _ _⟩

/-- A proof of `Implements` for a signature whose first argument is a borrowed object gives
an execution from `objEntryState`, in the layout `mkLayout`. -/
theorem Implements.eventually_obj {α : Type} {β : Sort u} [SysVObj α] [SysVFn β] (x0 : α)
    {O : Mem 64} (hx0 : SysVObj.At objAddr x0 O) (hO : ObjMemAbove O) {prog : Program}
    {entry : Kraken.Label} {f : α → β} {d k : Nat} (h : Implements prog entry f d k)
    (hl : layoutOk prog = true) (ra : Int64)
    (hpre : ∀ a m, SysVFn.Pre β a m := by intros; trivial) :
    ∃ hm : entry ∈ Kraken.Program.labels prog,
      Eventually (step1 (@Kraken.Program.toExecutable _ _ prog (mkLayout prog hl).toLayout))
        (fun st => st.pc = ra ∧
          SysV.Ret d (@Consts prog (mkLayout prog hl) ⋆ (StackArgs (List.replicate k 0)
            (objEntryState prog d k ra O).regs.rsp.toBitVec ⋆ Eq O)) ra
            (objEntryState prog d k ra O) st.data ∧
          SysVFn.Spec f (entryArgs (objEntryState prog d k ra O) (List.replicate k 0)) st.data)
        ⟨objEntryState prog d k ra O,
          ((@Kraken.Program.toExecutable _ _ prog (mkLayout prog hl).toLayout).labels.label?
            entry).get (@Kraken.label?_isSome_of_mem _ _ _ (mkLayout prog hl).toLayout _ hm)⟩ := by
  obtain ⟨hd, hk, hm, hspec⟩ := h
  letI := mkLayout prog hl
  exact ⟨hm, hspec (constsAligned_of_mod16 (by rw [mkLayout_addrOf_dataIdx]; rfl)) (Eq O) ra
    (List.replicate k 0) (by simp) _
    (objCall_pre x0 hx0 hO prog hl d k hd hk ra hpre)⟩

theorem floatArray_empty : SysVObj.At objAddr (⟨#[]⟩ : FloatArray) emptyObjMem := by
  refine ⟨.ofList [(2 ^ 33, (⟨1, 0, 8, LeanFFI.Layout.tagScalarArray⟩, .sarray 0 []))],
    encodesView_single (by decide) ?_, by decide, _, 0, [], rfl, rfl, rfl, rfl⟩
  simp only [FootAt, Obj.footprint, ObjHdr.elemSize, LeanFFI.Layout.linearMarkMask, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨emptyObjMem_size, by intro i h; simp at h⟩

/-- An empty `Array` of any element type has the footprint of an empty `ByteArray`. -/
theorem array_empty {α : Type} [LeanRepr α] [SysVBoxed α] :
    (SysVObj.array α).At objAddr (#[] : Array α) emptyObjMem := by
  refine ⟨.ofList [(2 ^ 33, (⟨1, 0, 0, LeanFFI.Layout.tagArray⟩, .array 0 []))],
    encodesView_single (by decide) ?_, by decide, _, 0, [], rfl, rfl, rfl,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩
  simp only [FootAt, Obj.footprint, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  exact ⟨emptyObjMem_size, by intro i h; simp at h⟩

/-- The footprint of the empty `String` at `objAddr`: `m_size = 1` (the NUL alone) at
`objAddr + 8` and `m_length = 0` at `objAddr + 24`. -/
def emptyStringMem : Mem 64 :=
  ((Int.toBytes 8 1).At (objAddr + 8)).union ((Int.toBytes 8 0).At (objAddr + 24))

theorem emptyStringMem_above : ObjMemAbove emptyStringMem := by
  intro a ha
  simp only [emptyStringMem, objAddr, union_eq, mem_union_iff, mem_At_iff,
    Int.toBytes_length] at ha
  rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> bv_omega

theorem string_empty : SysVObj.At objAddr "" emptyStringMem := by
  have hd :
      ((Int.toBytes 8 1).At (objAddr + 8)).inter ((Int.toBytes 8 0).At (objAddr + 24)) = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro a
    rw [inter_eq, mem_inter_iff]
    simp only [objAddr, mem_At_iff, Int.toBytes_length]
    rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, h⟩⟩
    bv_omega
  have h := sep_union_of_disjoint (P := Eq ((Int.toBytes 8 1).At (objAddr + 8))) rfl hd
  have h' := h
  rw [sep_comm] at h'
  refine ⟨.ofList [(2 ^ 33, (⟨1, 0, 0, LeanFFI.Layout.tagString⟩, .string 1 0 []))],
    encodesView_single (by decide) ?_, by decide, _, 1, rfl, rfl⟩
  simp only [FootAt, Obj.footprint, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  refine ⟨?_, ?_, by intro i h; simp at h⟩
  · rw [leBytes_eq_toBytes]
    exact bytesAt_of_sep h (by decide)
  · rw [leBytes_eq_toBytes]
    exact bytesAt_of_sep h' (by decide)

/-- **Non-vacuity of the float statement with a borrowed `ByteArray`.** A proof of
`Implements` for a signature whose first argument is a borrowed `ByteArray` (and whose other
arguments require nothing of memory, `hpre`), for a program meeting `layoutOk`, yields a
well-formed layout, `k` stack argument words, a memory `O` holding the footprint of an empty
`ByteArray` at the address in `rdi`, and an entry state satisfying the call precondition with
the frame `O`, from which every execution reaches the return address in a state satisfying the
postcondition. -/
theorem Implements.exists_run_byteArray {β : Sort u} [SysVFn β] {prog : Program}
    {entry : Kraken.Label} {f : ByteArray → β} {d k : Nat} (h : Implements prog entry f d k)
    (hl : layoutOk prog = true) (ra : Int64)
    (hpre : ∀ a m, SysVFn.Pre β a m := by intros; trivial) :
    ∃ (_ : WellFormedLayout prog) (hm : entry ∈ Kraken.Program.labels prog) (t : MachineData)
      (sa : List UInt64) (O : Mem 64), sa.length = k ∧
      SysVObj.At t.regs.rdi.toBitVec ByteArray.empty O ∧
      SysV.Call d (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ Eq O)) ra t ∧
      Eventually (step1 prog.toExecutable)
        (fun st => st.pc = ra ∧
          SysV.Ret d (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ Eq O)) ra t st.data ∧
          SysVFn.Spec f (entryArgs t sa) st.data)
        ⟨t, (prog.toExecutable.labels.label? entry).get (Kraken.label?_isSome_of_mem hm)⟩ := by
  obtain ⟨hm, hev⟩ :=
    Implements.eventually_obj ByteArray.empty byteArray_empty emptyObjMem_above h hl ra hpre
  have hd := h.1
  have hk := h.2.1
  exact ⟨mkLayout prog hl, hm, _, _, _, by simp, byteArray_empty,
    objCall_satisfiable prog hl _ _ hd hk ra emptyObjMem_above, hev⟩

end AsmExtern
