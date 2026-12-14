/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternal
import Challenge.Contract
import ChallengeFixture
import Kraken.Tactics
import Kraken.X64.Parser

/-! # The completed fixture for `Challenge/RSqrt/Fast.lean` (not a solution)

`rsqrt` returns `1` on every input. It is proved against `ChallengeFixture.AccurateRelaxed`
instead of `Accurate`, and `Frugal` is proved as stated. With the rational form in use,
`lake exe check --fixture` copies this file to `Challenge/RSqrt/Fast.lean` and checks it. -/

open Kraken.X64 Kraken.X64.Stack AsmExternal AsmExternal.FloatStep Challenge ChallengeFixture

def rsqrt_prototype : Float32 → Float32 := fun _ => 1

def rsqrt_prog : Program := ⸨prog|
rsqrt:
  movl $0x3f800000, %eax
  movd %eax, %xmm0
  ret
⸩

theorem rsqrt_spec : AsmExternal.ImplementsFloat rsqrt_prog "rsqrt" rsqrt_prototype := by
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

theorem rsqrt_accurate : AccurateRelaxed rsqrt := by
  intro x hx
  have hs := (Float32.toRat?_isSome_iff x).2 (Float32.isFiniteBits_of_isPositiveNormal hx)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
  have h1 : (rsqrt x).toRat? = some 1 := by
    show (1 : Float32).toRat? = some 1
    decide +kernel
  refine ⟨v, 1, hv, h1, by decide, fun hlo hhi => ?_⟩
  rw [show ((1 : Rat) - 1) ^ 2 = 0 by decide +kernel,
    show ((1 : Rat) + 1) ^ 2 = 4 by decide +kernel,
    show (1 : Rat) ^ 2 * v = v by rw [show (1 : Rat) ^ 2 = 1 by decide +kernel, Rat.one_mul]]
  exact ⟨Rat.le_trans (by decide) hlo, hhi⟩

theorem rsqrt_frugal : Frugal rsqrt_prog := by decide
