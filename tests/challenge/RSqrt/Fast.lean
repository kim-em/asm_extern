/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExtern
import MathlibFloat
import Mathlib.Analysis.Real.Sqrt
import Kraken.Tactics
import Kraken.X64.Parser

/-! # The completed fixture for `Challenge/RSqrt/Fast.lean` (not a solution)

`rsqrt` returns `1` on every input. It proves a relaxed `rsqrt_accurate`, with the bound `1`
instead of `0.00176`, required only on inputs in `[1, 4]`, and `rsqrt_frugal` as stated.
`lake exe check --fixture` copies this file to `Challenge/RSqrt/Fast.lean` and checks it. -/

open Kraken.X64 Kraken.X64.Stack AsmExtern AsmExtern.FloatStep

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

theorem rsqrt_accurate : ∀ x : Float32, x.IsPositiveNormal →
    (rsqrt x).IsFinite ∧ 0 < (rsqrt x).toReal ∧
      (1 ≤ x.toReal → x.toReal ≤ 4 → |(rsqrt x).toReal * Real.sqrt x.toReal - 1| ≤ 1) := by
  intro x _
  show (1 : Float32).IsFinite ∧ 0 < (1 : Float32).toReal ∧
    (1 ≤ x.toReal → x.toReal ≤ 4 → |(1 : Float32).toReal * Real.sqrt x.toReal - 1| ≤ 1)
  rw [Float32.toReal_one]
  refine ⟨by decide, one_pos, fun h1 h4 => ?_⟩
  have hlo : 1 ≤ Real.sqrt x.toReal := Real.one_le_sqrt.2 h1
  have hhi : Real.sqrt x.toReal ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  rw [abs_le]
  constructor <;> linarith

theorem rsqrt_frugal : rsqrt_prog.instructions.length ≤ 16 ∧
    ∀ i ∈ rsqrt_prog.instructions,
      i.isRet ∨ ¬ (i.isDivision ∨ i.isSquareRoot ∨ i.isCall ∨ i.accessesMemory) := by
  decide
