/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.X64.Sep
import Kraken.X64.Parser
public import AsmExtern

/-! # Indexed loads from read-only data (`docs/floats.md` §6.2)

Lookup tables in the routine's constants, read at `disp(%base,%index,scale)` with the base from
`lea T(%rip), %reg`: `pick` selects one of four `Float32` values by the low two bits of its
argument (`movss`), `nib` one of four `UInt32` values (an integer `movl`, with a displacement).
`asm_exec` proves the bounds goal of each load (the masked index keeps it inside the table) and
leaves an equation on the table entry. `one` is a load at `L(%rip)`. -/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExtern AsmExtern.FloatStep

public section

namespace AsmExternTests.FloatTable

namespace Pick

def prog : Program := ⸨prog|
pick:
  andl $3, %edi
  leaq .LT(%rip), %rax
  movss (%rax,%rdi,4), %xmm0
  ret
.LT:
⸩ ++ ([.byteArray ⟨#[0, 0, 0x80, 0x3f, 0, 0, 0, 0x40, 0, 0, 0, 0x3f, 0, 0, 0x80, 0xbf]⟩] : Program)

/-- The table: `1.0`, `2.0`, `0.5`, `-1.0`. -/
def table : List UInt32 := [0x3f800000, 0x40000000, 0x3f000000, 0xbf800000]

def pick.prototype (i : UInt32) : Float32 := Float32.ofBits (table[(i &&& 3).toNat]!)

theorem pick_admits : Profile.admits prog "pick" = true := by decide +kernel

/-- The number of data bytes, by `decide` after `FloatStep.dataSize_eq_data`. -/
example : Profile.dataSize prog = 16 := by
  rw [AsmExtern.FloatStep.dataSize_eq_data]; decide

theorem pick.spec : Implements prog "pick" pick.prototype := by
  asm_exec
  simp only [pick.prototype, F32.toBits_ofBits, toNat_setWidth_mul _ _ (by decide : 4 ≤ 8),
    BitVec.toNat_and, UInt32.toNat_and, UInt32.toNat_toBitVec, BitVec.toNat_ofNat,
    UInt32.reduceToNat]
  have h : i.toNat &&& 3 < 4 := Nat.lt_succ_of_le Nat.and_le_right
  generalize i.toNat &&& 3 = n at h ⊢
  rcases (by lia : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;> decide

#print axioms pick.spec

end Pick

@[asm_extern Pick.pick.spec] def pick := Pick.pick.prototype

namespace Nib

def prog : Program := ⸨prog|
nib:
  andl $3, %edi
  leaq .LT(%rip), %rcx
  movl 4(%rcx,%rdi,4), %eax
  ret
.LT:
⸩ ++ ([.byteArray ⟨#[0xff, 0xff, 0xff, 0xff, 10, 0, 0, 0, 20, 0, 0, 0, 30, 0, 0, 0, 40, 0, 0, 0]⟩] : Program)

def nib.prototype (i : UInt32) : UInt32 := [10, 20, 30, 40][(i &&& 3).toNat]!

theorem nib_admits : Profile.admits prog "nib" = true := by decide +kernel

theorem nib.spec : Implements prog "nib" nib.prototype := by
  asm_exec
  simp only [nib.prototype, BitVec.toNat_add, toNat_setWidth_mul _ _ (by decide : 4 ≤ 8),
    BitVec.toNat_and, UInt32.toNat_and, UInt32.toNat_toBitVec, BitVec.toNat_ofNat,
    UInt32.reduceToNat]
  have h : i.toNat &&& 3 < 4 := Nat.lt_succ_of_le Nat.and_le_right
  generalize i.toNat &&& 3 = n at h ⊢
  rcases (by lia : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;> decide

#print axioms nib.spec

end Nib

@[asm_extern Nib.nib.spec] def nib := Nib.nib.prototype

namespace One

def prog : Program := ⸨prog|
one:
  movss .LC1(%rip), %xmm0
  ret
.LC1:
⸩ ++ ([.byteArray ⟨#[0, 0, 0x80, 0x3f]⟩] : Program)

def one.prototype (_ : Float32) : Float32 := Float32.ofBits 0x3f800000

theorem one_admits : Profile.admits prog "one" = true := by decide +kernel

theorem one.spec : Implements prog "one" one.prototype := by
  asm_exec
  simp only [one.prototype, F32.toBits_ofBits]
  decide

end One

@[asm_extern One.one.spec] def one := One.one.prototype

/-! An unmasked index: the routine reads at `rdi * 4` past the table, for any `rdi`. The
bounds goal of the load is false (`rdi = 4`), and `asm_exec` leaves it. -/

namespace Unmasked

def prog : Program := ⸨prog|
pick:
  leaq .LT(%rip), %rax
  movss (%rax,%rdi,4), %xmm0
  ret
.LT:
⸩ ++ ([.byteArray ⟨#[0, 0, 0x80, 0x3f, 0, 0, 0, 0x40, 0, 0, 0, 0x3f, 0, 0, 0x80, 0xbf]⟩] : Program)

theorem admits : Profile.admits prog "pick" = true := by decide +kernel

/--
error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  13 ≤ a ≤ 18446744073709551615
where
 a := ↑(BitVec.toNat (t.regs.rdi.toBitVec * 4#64))
---
error: unsolved goals
x : WellFormedLayout prog
R : Std.ExtHashMap (BitVec 64) UInt8 → Prop
ra : Int64
t : MachineData
h_df : t.df = false
h_mem :
  (Eq ((Int.toBytes 8 ra.toBitVec.toInt).At t.regs.rsp.toBitVec) ⋆
      (Owned 0 (t.regs.rsp.toBitVec - 0#64) ⋆ (Consts prog ⋆ R)))
    t.dmem
h_consts :
  (Eq
        ([0, 0, 128, 63, 0, 0, 0, 64, 0, 0, 0, 63, 0, 0, 128, 191].At
          ((Kraken.Layout.apply prog x.toLayout).addrOf 4).toBitVec) ⋆
      (Eq ((Int.toBytes 8 ra.toBitVec.toInt).At t.regs.rsp.toBitVec) ⋆ (Owned 0 (t.regs.rsp.toBitVec - 0#64) ⋆ R)))
    t.dmem
i : UInt32
hi : BitVec.setWidth 32 t.regs.rdi.toBitVec = i.toBitVec
⊢ BitVec.ofInt 32
      (Int.ofBytes
        (List.take 4
          (List.drop (t.regs.rdi.toBitVec * 4#64).toNat [0, 0, 128, 63, 0, 0, 0, 64, 0, 0, 0, 63, 0, 0, 128, 191]))) =
    (Pick.pick.prototype i).toBits.toBitVec
-/
#guard_msgs (drop info, check all) in
example : Implements prog "pick" Pick.pick.prototype := by
  asm_exec
  -- The goal is false; `omega` (unlike `lia`) reports the counterexample.
  case bound => omega

end Unmasked

end AsmExternTests.FloatTable
