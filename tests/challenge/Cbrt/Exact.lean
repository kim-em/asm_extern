/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExtern
import MathlibFloat
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Kraken.Tactics
import Kraken.X64.Parser

/-! # The completed fixture for `Challenge/Cbrt/Exact.lean` (not a solution)

`cbrt` returns its argument (with NaN canonical), so it is correct only on `±0`, `±∞` and NaN. It
proves a relaxed `cbrt_correct`, on those inputs only, and `cbrt_small` as stated.
`lake exe check --fixture` copies this file to `Challenge/Cbrt/Exact.lean` and checks it. -/

open Kraken.X64 Kraken.X64.Stack AsmExtern AsmExtern.FloatStep

/-- A 32-bit `cmp x, c` followed by `jbe`: the jump is not taken exactly when `c < x`. -/
theorem above_iff (x c : BitVec 32) :
    ((((x - c).toNat : Int) != (x.toNat : Int) - (c.toNat : Int)) = false ∧
      (x - c == 0#32) = false) ↔
      c < x := by
  simp only [bne_eq_false_iff_eq, beq_eq_false_iff_ne, ne_eq]
  constructor
  · rintro ⟨h1, h2⟩; bv_omega
  · intro h; constructor <;> bv_omega

def cbrt.prototype : Float32 → Float32 := fun x => x

def cbrt.prog : Program := ⸨prog|
cbrt:
  movd %xmm0, %eax
  movl %eax, %ecx
  andl $0x7fffffff, %ecx
  cmpl $0x7f800000, %ecx
  jbe .Ldone
  movl $0x7fc00000, %eax
.Ldone:
  movd %eax, %xmm0
  ret
⸩

theorem cbrt.spec : AsmExtern.Implements cbrt.prog "cbrt" cbrt.prototype := by
  refine Implements.introConsts (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  split <;> (sym => kstep; tactic =>
    refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · exact Owned.intro hmem (Int.toBytes_length _ _)
    · rename_i h _
      simp (config := { zetaDelta := true }) only [SysVFn.Spec, entryArgs, xmmOf, HoldsIn,
        HoldsOut, SysVSSE.decode, SysVSSE.encode, SysVSSE.width, List.map] at h ⊢
      simp only [AvxReg.base, get512_set512_self, low_replaceLow, Nat.shiftRight_zero,
        BitVec.ofNat_toNat] at h ⊢
      generalize t.zmms.get512 RegMm.mm0 = X at h ⊢
      simp (disch := decide) only [BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq] at h ⊢
      generalize X.setWidth 32 = b at h ⊢
      rintro _ rfl
      simp only [cbrt.prototype, F32.toBits_ofBits, F32.canon, F32.isNaNBits]
      simp only [BitVec.unsigned, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
        BitVec.zero_eq] at h
      by_cases hn : 2139095040#32 < b &&& 2147483647#32 <;>
        simp only [hn, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
      all_goals first
        | decide
        | (generalize b &&& 2147483647#32 = a at h hn; bv_omega))

@[asm_extern cbrt.spec] def cbrt := cbrt.prototype

theorem cbrt_correct : ∀ x : Float32, (¬ x.IsFinite ∨ x.toReal = 0) → cbrt x = x :=
  fun _ _ => rfl

theorem cbrt_small : (∀ d ∈ cbrt.prog, ¬ d matches .instr (.regular _ _ (.call _))) ∧
    (AsmExtern.dataBytes cbrt.prog).length ≤ 1024 := by
  decide
