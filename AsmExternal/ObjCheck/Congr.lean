/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Kraken.X64.Semantics

public section

namespace AsmExternal.ObjCheck

/-- Kraken reads an immediate operand only through its truncation to the operand width. -/
theorem imm_interp_congr {w : Width} [Kraken.Labels] [AddressSize] (i j : Int64)
    (h : i.toBitVec.truncate w.bits = j.toBitVec.truncate w.bits)
    (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Kraken.Effects MachineData) :
    Operand.interp (w := w) (.imm (.int64 i)) s p ret =
      Operand.interp (.imm (.int64 j)) s p ret := by
  cases w <;> simp_all [Operand.interp, ConstExpr.interp!]

/-- Kraken reads an immediate shift count only through its low 8 bits. -/
theorem count_interp_congr [Kraken.Labels] (i j : Int64)
    (h : i.toBitVec.truncate 8 = j.toBitVec.truncate 8) (s : MachineData) (p : Std.Rco Int64) :
    ShiftCountExpr.interp (.imm8 (.int64 i)) s p = ShiftCountExpr.interp (.imm8 (.int64 j)) s p := by
  simp only [ShiftCountExpr.interp, ConstExpr.interp!, BitVec.take,
    ← BitVec.setWidth_eq_extractLsb' (show 8 ≤ 64 by decide)]
  simpa [BitVec.truncate_eq_setWidth] using h

/-! ## Instruction-level congruence

For every operation of the integer profile with an immediate operand, two immediates with the same
effective bits give the same semantics. These are the positions that the object check compares by
effective bits (`Canon.lean`). -/

section
variable [Kraken.Labels] [AddressSize] {w : Width} (i j : Int64)
  (h : i.toBitVec.truncate w.bits = j.toBitVec.truncate w.bits)
  (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Kraken.Effects MachineData)
  (jmp : Int64 → MachineData → Kraken.Effects MachineData)
include h

theorem mov_imm_congr (d : Dst w) :
    Operation.interp (.mov d (.imm (.int64 i))) p s next jmp =
      Operation.interp (.mov d (.imm (.int64 j))) p s next jmp := by
  simp only [Operation.interp, imm_interp_congr i j h]

theorem add_imm_congr (d : Dst w) :
    Operation.interp (.add d (.imm (.int64 i))) p s next jmp =
      Operation.interp (.add d (.imm (.int64 j))) p s next jmp := by
  simp only [Operation.interp, imm_interp_congr i j h]

theorem adc_imm_congr (d : Dst w) :
    Operation.interp (.adc d (.imm (.int64 i))) p s next jmp =
      Operation.interp (.adc d (.imm (.int64 j))) p s next jmp := by
  simp only [Operation.interp, imm_interp_congr i j h]

theorem sub_imm_congr (d : Dst w) :
    Operation.interp (.sub d (.imm (.int64 i))) p s next jmp =
      Operation.interp (.sub d (.imm (.int64 j))) p s next jmp := by
  simp only [Operation.interp, imm_interp_congr i j h]

theorem sbb_imm_congr (d : Dst w) :
    Operation.interp (.sbb d (.imm (.int64 i))) p s next jmp =
      Operation.interp (.sbb d (.imm (.int64 j))) p s next jmp := by
  simp only [Operation.interp, imm_interp_congr i j h]

theorem and_imm_congr (d : Dst w) :
    Operation.interp (.and d (.imm (.int64 i))) p s next jmp =
      Operation.interp (.and d (.imm (.int64 j))) p s next jmp := by
  simp only [Operation.interp, imm_interp_congr i j h]

theorem or_imm_congr (d : Dst w) :
    Operation.interp (.or d (.imm (.int64 i))) p s next jmp =
      Operation.interp (.or d (.imm (.int64 j))) p s next jmp := by
  simp only [Operation.interp, imm_interp_congr i j h]

theorem xor_imm_congr (d : Dst w) :
    Operation.interp (.xor d (.imm (.int64 i))) p s next jmp =
      Operation.interp (.xor d (.imm (.int64 j))) p s next jmp := by
  simp only [Operation.interp, imm_interp_congr i j h]

theorem btc_imm_congr (d : Dst w) :
    Operation.interp (.btc d (.imm (.int64 i))) p s next jmp =
      Operation.interp (.btc d (.imm (.int64 j))) p s next jmp := by
  simp only [Operation.interp, imm_interp_congr i j h]

theorem cmp_imm_congr (a : RegOrMem w) :
    Operation.interp (.cmp a (.imm (.int64 i))) p s next jmp =
      Operation.interp (.cmp a (.imm (.int64 j))) p s next jmp := by
  simp only [Operation.interp, imm_interp_congr i j h]

theorem test_imm_congr (a : RegOrMem w) :
    Operation.interp (.test a (.imm (.int64 i))) p s next jmp =
      Operation.interp (.test a (.imm (.int64 j))) p s next jmp := by
  simp only [Operation.interp, imm_interp_congr i j h]

theorem imul_imm_congr (d : Option (Dst w)) (a : RegOrMem w) :
    Operation.interp (.imul d a (.imm (.int64 i))) p s next jmp =
      Operation.interp (.imul d a (.imm (.int64 j))) p s next jmp := by
  simp only [Operation.interp, imm_interp_congr i j h]

end

section
variable [Kraken.Labels] [AddressSize] {w : Width} (i j : Int64)
  (h : i.toBitVec.truncate 8 = j.toBitVec.truncate 8)
  (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Kraken.Effects MachineData)
  (jmp : Int64 → MachineData → Kraken.Effects MachineData)
include h

theorem shl_count_congr (d : Dst w) :
    Operation.interp (.shl d (.imm8 (.int64 i))) p s next jmp =
      Operation.interp (.shl d (.imm8 (.int64 j))) p s next jmp := by
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth] at h
  simp only [Operation.interp, ShiftCountExpr.interpMasked, ShiftCountExpr.interp,
    ConstExpr.interp!, BitVec.take, ← BitVec.setWidth_eq_extractLsb' (show 8 ≤ 64 by decide), h]

theorem shr_count_congr (d : Dst w) :
    Operation.interp (.shr d (.imm8 (.int64 i))) p s next jmp =
      Operation.interp (.shr d (.imm8 (.int64 j))) p s next jmp := by
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth] at h
  simp only [Operation.interp, ShiftCountExpr.interpMasked, ShiftCountExpr.interp,
    ConstExpr.interp!, BitVec.take, ← BitVec.setWidth_eq_extractLsb' (show 8 ≤ 64 by decide), h]

theorem sar_count_congr (d : Dst w) :
    Operation.interp (.sar d (.imm8 (.int64 i))) p s next jmp =
      Operation.interp (.sar d (.imm8 (.int64 j))) p s next jmp := by
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth] at h
  simp only [Operation.interp, ShiftCountExpr.interpMasked, ShiftCountExpr.interp,
    ConstExpr.interp!, BitVec.take, ← BitVec.setWidth_eq_extractLsb' (show 8 ≤ 64 by decide), h]

theorem rol_count_congr (d : Dst w) :
    Operation.interp (.rol d (.imm8 (.int64 i))) p s next jmp =
      Operation.interp (.rol d (.imm8 (.int64 j))) p s next jmp := by
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth] at h
  simp only [Operation.interp, ShiftCountExpr.interpMasked, ShiftCountExpr.interp,
    ConstExpr.interp!, BitVec.take, ← BitVec.setWidth_eq_extractLsb' (show 8 ≤ 64 by decide), h]

theorem ror_count_congr (d : Dst w) :
    Operation.interp (.ror d (.imm8 (.int64 i))) p s next jmp =
      Operation.interp (.ror d (.imm8 (.int64 j))) p s next jmp := by
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth] at h
  simp only [Operation.interp, ShiftCountExpr.interpMasked, ShiftCountExpr.interp,
    ConstExpr.interp!, BitVec.take, ← BitVec.setWidth_eq_extractLsb' (show 8 ≤ 64 by decide), h]

theorem rcl_count_congr (d : Dst w) :
    Operation.interp (.rcl d (.imm8 (.int64 i))) p s next jmp =
      Operation.interp (.rcl d (.imm8 (.int64 j))) p s next jmp := by
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth] at h
  simp only [Operation.interp, ShiftCountExpr.interpMasked, ShiftCountExpr.interp,
    ConstExpr.interp!, BitVec.take, ← BitVec.setWidth_eq_extractLsb' (show 8 ≤ 64 by decide), h]

theorem rcr_count_congr (d : Dst w) :
    Operation.interp (.rcr d (.imm8 (.int64 i))) p s next jmp =
      Operation.interp (.rcr d (.imm8 (.int64 j))) p s next jmp := by
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth] at h
  simp only [Operation.interp, ShiftCountExpr.interpMasked, ShiftCountExpr.interp,
    ConstExpr.interp!, BitVec.take, ← BitVec.setWidth_eq_extractLsb' (show 8 ≤ 64 by decide), h]

theorem shld_count_congr (d : Dst w) (r : Reg w) :
    Operation.interp (.shld d r (.imm8 (.int64 i))) p s next jmp =
      Operation.interp (.shld d r (.imm8 (.int64 j))) p s next jmp := by
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth] at h
  simp only [Operation.interp, ShiftCountExpr.interpMasked, ShiftCountExpr.interp,
    ConstExpr.interp!, BitVec.take, ← BitVec.setWidth_eq_extractLsb' (show 8 ≤ 64 by decide), h]

theorem shrd_count_congr (d : Dst w) (r : Reg w) :
    Operation.interp (.shrd d r (.imm8 (.int64 i))) p s next jmp =
      Operation.interp (.shrd d r (.imm8 (.int64 j))) p s next jmp := by
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth] at h
  simp only [Operation.interp, ShiftCountExpr.interpMasked, ShiftCountExpr.interp,
    ConstExpr.interp!, BitVec.take, ← BitVec.setWidth_eq_extractLsb' (show 8 ≤ 64 by decide), h]

end

end AsmExternal.ObjCheck
