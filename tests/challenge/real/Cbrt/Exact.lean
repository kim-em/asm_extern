/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternal
import Challenge.Contract
import Challenge.ContractReal
import ChallengeFixture
import Kraken.Tactics
import Kraken.X64.Parser

/-! # The completed fixture for `Challenge/Cbrt/Exact.lean` (not a solution)

`cbrt` returns its argument (with NaN canonical), so it is correct only on `±0`, `±∞` and NaN. It
is proved against `ChallengeFixture.CbrtRelaxedReal` instead of `∀ x, cbrt x = ieeeCbrt x`.
With the real form in use, `lake exe check --fixture` copies this file to
`Challenge/Cbrt/Exact.lean` and checks it. -/

open Kraken.X64 Kraken.X64.Stack AsmExternal AsmExternal.FloatStep Challenge ChallengeFixture

/-- A 32-bit `cmp x, c` followed by `jbe`: the jump is not taken exactly when `c < x`. -/
theorem above_iff (x c : BitVec 32) :
    ((((x - c).toNat : Int) != (x.toNat : Int) - (c.toNat : Int)) = false ∧
      (x - c == 0#32) = false) ↔
      c < x := by
  simp only [bne_eq_false_iff_eq, beq_eq_false_iff_ne, ne_eq]
  constructor
  · rintro ⟨h1, h2⟩; bv_omega
  · intro h; constructor <;> bv_omega

def cbrt_prototype : Float32 → Float32 := fun x => x

def cbrt_prog : Program := ⸨prog|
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

theorem cbrt_spec : AsmExternal.ImplementsFloat cbrt_prog "cbrt" cbrt_prototype := by
  refine ImplementsFloat.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  split <;> (sym => kstep; tactic =>
    refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · exact Owned.intro hmem (Int.toBytes_length _ _)
    · rename_i h _
      simp (config := { zetaDelta := true }) only [SysVFnF.Spec, entryArgs, xmmOf, HoldsIn,
        HoldsOut, SysVSSE.decode, SysVSSE.encode, SysVSSE.width, List.map] at h ⊢
      simp only [AvxReg.base, get512_set512_self, low_replaceLow, Nat.shiftRight_zero,
        BitVec.ofNat_toNat] at h ⊢
      generalize t.zmms.get512 RegMm.mm0 = X at h ⊢
      simp (disch := decide) only [BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq] at h ⊢
      generalize X.setWidth 32 = b at h ⊢
      rintro _ rfl
      simp only [cbrt_prototype, F32.toBits_ofBits, F32.canon, F32.isNaNBits]
      simp only [BitVec.unsigned, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
        BitVec.zero_eq] at h
      by_cases hn : 2139095040#32 < b &&& 2147483647#32 <;>
        simp only [hn, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
      all_goals first
        | decide
        | (generalize b &&& 2147483647#32 = a at h hn; bv_omega))

@[asm_extern cbrt_spec] def cbrt := cbrt_prototype

theorem cbrt_correct : CbrtRelaxedReal cbrt := by
  intro x hx
  show x = ChallengeReal.ieeeCbrt x
  unfold ChallengeReal.ieeeCbrt
  rcases hx with h | h <;> simp [h]
