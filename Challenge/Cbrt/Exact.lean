/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExtern
import MathlibFloat
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # A correctly rounded cube root

Implement `cbrt`, the cube root on `Float32`, correctly rounded to nearest with ties to even, in
x86-64 assembly. Its code, measured on the linked image, is at most 4 KiB.

Target: at most 3 ns per call in throughput and at most 14 ns per call in latency on an AMD EPYC
(Zen 4), shared VM, measured with `Challenge/bench/run.sh`. For comparison, `cr_cbrtf` at CORE-MATH
e47f6991 (gcc 11.5 -O3 -march=x86-64) measures 4.4 ns and 14.7 ns there. The same `cr_cbrtf` code
ships as `cbrtf` in glibc 2.41 and later. -/

def cbrt.prototype : Float32 → Float32 := sorry
def cbrt.prog : Program := sorry
theorem cbrt.spec : AsmExtern.Implements cbrt.prog "cbrt" cbrt.prototype := sorry
@[asm_extern cbrt.spec] def cbrt := cbrt.prototype

/-- `cbrt` is the cube root, correctly rounded to nearest `Float32` with ties to even:
* `±0 ↦ ±0` and `±∞ ↦ ±∞`, keeping the sign, and `NaN ↦ NaN`;
* every other `x`, including negative and subnormal ones, maps to the real `y` with
  `y ^ 3 = x.toReal`, rounded to nearest, ties to even. -/
theorem cbrt_correct : ∀ x : Float32, cbrt x =
    if x.IsFinite ∧ x.toReal ≠ 0 then
      Real.toNearestFloat32
        (if 0 ≤ x.toReal then x.toReal ^ (3⁻¹ : ℝ) else -((-x.toReal) ^ (3⁻¹ : ℝ)))
    else x := sorry

/-- No call, and at most 1 KiB of data. -/
theorem cbrt_small : (∀ d ∈ cbrt.prog, ¬ d matches .instr (.regular _ _ (.call _))) ∧
    (AsmExtern.dataBytes cbrt.prog).length ≤ 1024 := sorry
