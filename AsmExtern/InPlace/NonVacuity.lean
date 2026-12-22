/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.NonVacuityObject
public import AsmExtern.InPlace.Spec
import all Kraken.Separation
import all Kraken.Mem

/-!
# Non-vacuity of the in-place precondition

`PreInPlace.satisfiable`: the entry state of `objCall_satisfiable`, with an empty `ByteArray`'s
footprint at `2^33` and four count bytes holding `v` at `2^33` itself, satisfies `PreInPlace` for
the call `(v, ByteArray.empty)` with that footprint as the frame, for every count `v`. So the
precondition holds at some entry state for each count, and each branch of `ImplementsInPlace`
(the in-place exit and the fallback) is about at least one execution.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open Std.ExtHashMap
open scoped AsmExtern.InPlace

public section

namespace AsmExtern

/-- The four bytes of a count `v` at `objAddr`. -/
def rcMem (v : Int32) : Mem 64 := (Int.toBytes 4 v.toInt).At objAddr

theorem rcMem_disjoint (v : Int32) : (rcMem v).inter emptyObjMem = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro a
  rw [inter_eq, mem_inter_iff]; rintro ⟨h1, h2⟩
  simp only [rcMem, emptyObjMem, objAddr, mem_At_iff, Int.toBytes_length] at h1 h2
  obtain ⟨i, hi, rfl⟩ := h1
  obtain ⟨j, hj, e⟩ := h2
  bv_omega

theorem rcMem_above (v : Int32) : ObjMemAbove ((rcMem v).union emptyObjMem) := by
  intro a ha
  rw [union_eq, mem_union_iff] at ha
  rcases ha with ha | ha
  · simp only [rcMem, objAddr, mem_At_iff, Int.toBytes_length] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    bv_omega
  · exact emptyObjMem_above a ha

theorem sizeAt_empty : SizeAt objAddr ByteArray.empty emptyObjMem :=
  ⟨byteArray_empty.byteArray_addr, byteArray_empty.byteArray_size⟩

/-- **Non-vacuity of `PreInPlace`**, for every count `v`. -/
theorem PreInPlace.satisfiable (p : Program) (hl : layoutOk p = true) (d k : Nat)
    (hd : d ≤ maxStack) (hk : k ≤ maxStackArgs) (ra : Int64) (v : Int32) :
    @PreInPlace d p (mkLayout p hl) (Eq emptyObjMem) ByteArray _ (List.replicate k 0) ra
      (objEntryState p d k ra ((rcMem v).union emptyObjMem)) (v, ByteArray.empty) := by
  letI := mkLayout p hl
  have ht := objCall_satisfiable p hl d k hd hk ra (rcMem_above v)
  refine ⟨ht.1, ht.2.1, ?_⟩
  refine sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun m hm => ?_) h) h) h) ht.2.2
  subst hm
  have hsplit := sep_union_of_disjoint (P := Eq (rcMem v)) rfl (rcMem_disjoint v)
  have hrdi : (objEntryState p d k ra ((rcMem v).union emptyObjMem)).regs.rdi.toBitVec =
      objAddr := rfl
  rw [hrdi]
  refine sep_mono (fun _ h => h) (fun m hm => ?_) hsplit
  subst hm
  dsimp only
  split
  · show (Eq (([] : List UInt8).At (objAddr + 24)) ⋆ _) _
    rw [eq_nil_At, emp_sep]
    exact ⟨rfl, sizeAt_empty, trivial⟩
  · exact ⟨rfl, byteArray_empty, trivial⟩

end AsmExtern
