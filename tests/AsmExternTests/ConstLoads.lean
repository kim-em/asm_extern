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

/-! # Stepping RIP-relative constant loads with `kstep`

`mulsd`/`addsd` with an `L(%rip)` operand load a `.quad`-sized constant inside the row's
semantics, where `kstep` applies Kraken's `load_sep` and leaves its premises. The proof discharges
them from the framed constants (`consts_frame`, `consts_slice`, `slice_length`), at default
`maxHeartbeats` and `maxRecDepth`, and elaborates a term against the goal right after the first
load. The routine computes `x * 3.0 + 0.5` on the bits, as x86 does (the result's NaN encoding is
not canonicalized, so this is a `CallSpec` on the bits, not an `Implements`). The profile
facts are proved by the elaborator's `decide`. -/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExtern AsmExtern.FloatStep

public section

namespace AsmExternTests.ConstLoads

def code : Program := ⸨prog|
fma3:
  mulsd .LC3(%rip), %xmm0
  addsd .LCh(%rip), %xmm0
  ret
.LC3:
⸩

/-- `3.0` at `.LC3` and `0.5` at `.LCh`, as binary64, little-endian. -/
def prog : Program :=
  code ++ [.byteArray ⟨#[0, 0, 0, 0, 0, 0, 8, 0x40]⟩, .label ".LCh",
    .byteArray ⟨#[0, 0, 0, 0, 0, 0, 0xe0, 0x3f]⟩]

theorem admits : Profile.admits prog "fma3" [] = true := by decide

theorem code_length : (Profile.code prog).length = 4 := by decide

theorem tail_length : (Profile.tail prog).length = 4 := by decide

theorem dataBytes_length : (dataBytes prog).length = 16 := by decide

theorem dataBytes_prog :
    dataBytes prog = [0, 0, 0, 0, 0, 0, 8, 0x40, 0, 0, 0, 0, 0, 0, 0xe0, 0x3f] := by decide

/-- The routine's result: `x * 3.0 + 0.5` in x86's binary64 arithmetic, on the bits. -/
theorem spec [WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec prog "fma3" ra (fun t => SysV.Call 0 (Consts prog ⋆ R) ra t)
      (fun t s => SysV.Ret 0 (Consts prog ⋆ R) ra t s ∧
        (s.zmms.get512 RegMm.mm0).setWidth 64 =
          X86Float.F64.add (X86Float.F64.mul ((t.zmms.get512 RegMm.mm0).setWidth 64)
            0x4008000000000000#64) 0x3fe0000000000000#64) (by decide) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  have hc := consts_frame (Profile.admitsRows_of_admits admits) hmem
  have hd := dataBytes_length
  have hlen : (dataBytes prog).length ≤ 2 ^ 64 := by rw [hd]; decide
  have h4 := code_length
  rw [h4] at hc
  have h6 : prog.toExecutable.addrOf 6 = prog.toExecutable.addrOf 4 + 8 := by
    have := Profile.addrOf_tail (p := prog) 2 (by rw [tail_length]; decide)
    rw [h4] at this
    exact this
  have hin1 : ((prog.toExecutable.addrOf 4).toBitVec -
      (prog.toExecutable.addrOf 4).toBitVec).toNat + 8 ≤ (dataBytes prog).length := by
    rw [BitVec.sub_self, hd]; decide
  have hin2 : ((prog.toExecutable.addrOf 6).toBitVec -
      (prog.toExecutable.addrOf 4).toBitVec).toNat + 8 ≤ (dataBytes prog).length := by
    rw [h6, Int64.toBitVec_add, add_sub_base', hd]; decide
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.setWidth_eq, ofInt_int64]
      asm_exec_norm
      rw [rip_base]
      exact consts_slice hc hlen hin1
  case h_len => tactic => exact slice_length hin1
  -- A term elaborated against the goal right after the load's premises (here `id ?_`; any `exact`
  -- or `refine` with a term): `kstep` has normalized the goal, so this does not evaluate the
  -- load's address over the layout.
  tactic =>
  refine id ?_
  have hb := dataBytes_prog
  have ho2 : ((prog.toExecutable.addrOf 6).toBitVec -
      (prog.toExecutable.addrOf 4).toBitVec).toNat = 8 := by
    rw [h6, Int64.toBitVec_add, add_sub_base']; rfl
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.setWidth_eq, ofInt_int64]
      asm_exec_norm
      rw [rip_base]
      exact consts_slice hc hlen hin2
  case h_len => tactic => exact slice_length hin2
  kstep
  tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) only [AvxReg.base, get512_set512_self,
      low_replaceLow64, BitVec.ofNat_toNat, BitVec.sub_self, BitVec.toNat_zero, ho2, hb]
    have k3 : BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 0
        [0, 0, 0, 0, 0, 0, 8, 64, 0, 0, 0, 0, 0, 0, 224, 63]))) = 0x4008000000000000#64 := by decide
    have k05 : BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 8
        [0, 0, 0, 0, 0, 0, 8, 64, 0, 0, 0, 0, 0, 0, 224, 63]))) = 0x3fe0000000000000#64 := by decide
    simp (disch := decide) only [k3, k05, setWidth_replaceLow_le, BitVec.setWidth_setWidth_of_le,
      BitVec.setWidth_eq, FloatWidth.add, FloatWidth.mul]

end AsmExternTests.ConstLoads
