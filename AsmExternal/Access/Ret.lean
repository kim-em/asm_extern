/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Access.Defs

/-!
# The access rule at `ret`

From a state whose data memory still holds the return cell at an entry-aligned `rsp`, `ret` issues
exactly one data request, the 8-byte read of the slot, and transfers to the return address with
`rsp + 8` and memory unchanged (`ret_of_cell`, and `ret_of_call` for the call precondition itself).

Kraken's `Mem.loadInt` returns an *unsigned* integer, and `ret` uses its low 64 bits
(`retCell_load`). At an entry-aligned `rsp` the slot does not wrap around the address space, so
`require_access` issues it as one span (`require_access_single`).
-/

open Kraken (Labels)
open Kraken.X64
open Kraken.X64.Stack

@[expose] public section

namespace AsmExternal.IntProfile

/-- An intact return cell loads as an *unsigned* integer whose low 64 bits are `ra`. -/
theorem retCell_load (ra : Int64) (rsp : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (h : m =⋆ RetCell ra rsp ⋆ R) :
    ∃ i, Mem.loadInt m rsp 8 = some i ∧ BitVec.ofInt 64 i = ra.toBitVec :=
  ⟨_, Mem.loadInt_sep _ rsp 8 R m h (Int.toBytes_length 8 _) (by decide),
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec⟩

/-- The slot at an entry-aligned `rsp`, as one span. -/
def slot (rsp : BitVec 64) (h : rsp.toNat % 16 = 8) : Std.Rco Kraken.AddressBound :=
  ⟨rsp.toFin.castSucc, ⟨rsp.toNat + 8, by have := rsp.isLt; simp only [UInt64.size]; omega⟩⟩

/-- `require_access` splits a wrapping access in two (`Kraken/Effects.lean`). At an aligned `rsp`
the slot does not wrap, so it issues exactly one span. -/
theorem require_access_single {Data} (acc : Std.Rco Kraken.AddressBound →
      (Unit → Kraken.Effects Data) → Kraken.Effects Data)
    (rsp : BitVec 64) (halign : rsp.toNat % 16 = 8) (ok : Unit → Kraken.Effects Data) :
    Kraken.require_access acc rsp 8 ok = acc (slot rsp halign) ok := by
  have hlt := rsp.isLt
  have h : rsp.toFin.castSucc.val + (8 : UInt64).toNat ≤ UInt64.size := by
    simp [UInt64.size]; omega
  simp only [Kraken.require_access]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  rfl

/-- `ret`, given that the slot loads as an unsigned integer whose low 64 bits are `ra`. -/
theorem ret_step [Labels] (s : MachineData) (p : Std.Rco Int64) (ra : Int64) (i : Int)
    (hload : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some i)
    (hi : BitVec.ofInt 64 i = ra.toBitVec) :
    tree (.regular .W64 .W64 .ret) s p =
      .require_exec_access p (fun _ =>
        Kraken.require_access .require_read_access s.regs.rsp.toBitVec 8 (fun _ =>
          .done ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, ra⟩)) := by
  simp only [tree, Instr.interp, Operation.interp, MachineData.load]
  have hg : s.regs.get64 .rsp = s.regs.rsp.toBitVec := rfl
  simp only [hg, Width.bytes, Width.bits]
  have h8 : (UInt64.ofNat 8) = 8 := rfl
  rw [h8]
  simp only [hload, hi, Int64.ofBitVec_toBitVec]

/-- `ret` from any state whose data memory holds the return cell at an entry-aligned `rsp`:
exactly one data request, the read of the slot, then the transfer to `ra` with `rsp + 8` and
memory unchanged. -/
theorem ret_of_cell [Labels] (R : Mem 64 → Prop) (ra : Int64) (s : MachineData)
    (halign : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hmem : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ R) (p : Std.Rco Int64) :
    tree (.regular .W64 .W64 .ret) s p =
      .require_exec_access p (fun _ =>
        .require_read_access (slot s.regs.rsp.toBitVec halign) (fun _ =>
          .done ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, ra⟩)) := by
  obtain ⟨i, hl, hi⟩ := retCell_load ra _ _ _ hmem
  rw [ret_step s p ra i hl hi, require_access_single _ _ halign]

/-- `ret` from a state satisfying the call precondition. -/
theorem ret_of_call [Labels] (d : Nat) (R : Mem 64 → Prop) (ra : Int64) (s : MachineData)
    (h : SysV.Call d R ra s) (p : Std.Rco Int64) :
    tree (.regular .W64 .W64 .ret) s p =
      .require_exec_access p (fun _ =>
        .require_read_access (slot s.regs.rsp.toBitVec h.1) (fun _ =>
          .done ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, ra⟩)) :=
  ret_of_cell _ ra s h.1 h.2.2 p

end AsmExternal.IntProfile
