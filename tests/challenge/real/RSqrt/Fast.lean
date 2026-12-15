/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExtern
import Challenge.Contract
import Challenge.ContractReal
import ChallengeFixture
import Kraken.Tactics
import Kraken.X64.Parser

/-! # The completed fixture for `Challenge/RSqrt/Fast.lean` (not a solution)

`rsqrt` returns `1` on every input. It is proved against `ChallengeFixture.AccurateRelaxedReal`
instead of `Accurate`, and `Frugal` is proved as stated. Like the setup file, it states `Accurate`
and `Frugal` itself, and the checker checks that they are the frozen ones. With the real form in
use, `lake exe check --fixture` copies this file to `Challenge/RSqrt/Fast.lean` and checks it. -/

/-- On positive normal inputs, the output is positive and finite, with relative error at most
`0.00176`. -/
def Accurate (f : Float32 → Float32) : Prop :=
  ∀ x : Float32, x.IsPositiveNormal →
    (f x).IsFinite ∧ 0 < (f x).toReal ∧ |(f x).toReal * Real.sqrt x.toReal - 1| ≤ 0.00176

/-- No square root, reciprocal square root, reciprocal or division instructions (any width,
scalar or packed); no memory accesses besides the final `ret`; no calls; at most 16
instructions in total. Anything else Kraken models is allowed. -/
def Frugal (p : Program) : Prop :=
  (Challenge.instructions p).length ≤ 16 ∧
    ∀ i ∈ Challenge.instructions p, Challenge.frugalInstr i = true

instance (p : Program) : Decidable (Frugal p) := inferInstanceAs (Decidable (_ ∧ _))

open Kraken.X64 Kraken.X64.Stack AsmExtern AsmExtern.FloatStep ChallengeFixture

def rsqrt_prototype : Float32 → Float32 := fun _ => 1

def rsqrt_prog : Program := ⸨prog|
rsqrt:
  movl $0x3f800000, %eax
  movd %eax, %xmm0
  ret
⸩

theorem rsqrt_spec : AsmExtern.ImplementsFloat rsqrt_prog "rsqrt" rsqrt_prototype := by
  refine ImplementsFloat.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) only [SysVFnF.Spec, entryArgs, xmmOf, HoldsIn,
      HoldsOut, SysVSSE.decode, SysVSSE.encode, SysVSSE.width, List.map]
    intro _ _
    rw [get512_set512_self, low_replaceLow]
    exact (by decide : BitVec.setWidth 32 1065353216#128 = (1 : Float32).toBits.toBitVec)

@[asm_extern rsqrt_spec] def rsqrt := rsqrt_prototype

theorem rsqrt_accurate : AccurateRelaxedReal rsqrt := by
  intro x _
  show (1 : Float32).IsFinite ∧ 0 < (1 : Float32).toReal ∧
    (1 ≤ x.toReal → x.toReal ≤ 4 → |(1 : Float32).toReal * Real.sqrt x.toReal - 1| ≤ 1)
  rw [Float32.toReal_one]
  refine ⟨by decide, one_pos, fun h1 h4 => ?_⟩
  have hlo : 1 ≤ Real.sqrt x.toReal := Real.one_le_sqrt.2 h1
  have hhi : Real.sqrt x.toReal ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  rw [abs_le]
  constructor <;> linarith

theorem rsqrt_frugal : Frugal rsqrt_prog := by decide
