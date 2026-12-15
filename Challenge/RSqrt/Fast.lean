/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExtern
import MathlibFloat
import Mathlib.Analysis.Real.Sqrt

/-! # An inverse square root

Implement `rsqrt`, an approximation to `x ↦ 1/√x` on `Float32`, in x86-64 assembly. -/

def rsqrt.prototype : Float32 → Float32 := sorry
def rsqrt.prog : Program := sorry
theorem rsqrt.spec : AsmExtern.Implements rsqrt.prog "rsqrt" rsqrt.prototype := sorry
@[asm_extern rsqrt.spec] def rsqrt := rsqrt.prototype

/-- On positive normal inputs, the output is positive and finite, with relative error at most
`0.00176`. -/
theorem rsqrt_accurate : ∀ x : Float32, x.IsPositiveNormal →
    (rsqrt x).IsFinite ∧ 0 < (rsqrt x).toReal ∧
      |(rsqrt x).toReal * Real.sqrt x.toReal - 1| ≤ 0.00176 := sorry

/-- At most 16 instructions; no division, square root or call, and no memory access besides a
`ret`. -/
theorem rsqrt_frugal : rsqrt.prog.instructions.length ≤ 16 ∧
    ∀ i ∈ rsqrt.prog.instructions,
      i.isRet ∨ ¬ (i.isDivision ∨ i.isSquareRoot ∨ i.isCall ∨ i.accessesMemory) := sorry
