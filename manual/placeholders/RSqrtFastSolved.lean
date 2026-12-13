/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
-- PLACEHOLDER, NOT A SOLUTION. This stand-in only shows how the manual elides long bodies. Its
-- routine returns its argument unchanged, its proofs are `sorry`, and it is never built.
import AsmExternal
import AsmExternalMathlib.FloatReal   -- Float32.toReal, isPositiveNormal, toNearestFloat32
import Challenge.Contract

/-! # An inverse square root

Implement `rsqrt`, an approximation to `x ↦ 1/√x` on `Float32`, in x86-64 assembly.

Rules:
* Fill in every `sorry`.
* Do not change `Accurate`, `Frugal`, or the statements of the theorems.
* No `native_decide` or `bv_decide`. The checker rejects them, and any other axiom beyond
  `propext`, `Classical.choice` and `Quot.sound`.
* `lake build` and `lake exe check` must succeed. -/

-- `Accurate` and `Frugal` are defined in `Challenge.Contract`, which the checker owns:
--
-- /-- On positive normal inputs, the output is positive and finite, with relative error at
-- most `0.00176`. -/
-- def Accurate (f : Float32 → Float32) : Prop :=
--   ∀ x : Float32, x.isPositiveNormal →
--     (f x).isFinite ∧ 0 < (f x).toReal ∧
--     |(f x).toReal * Real.sqrt x.toReal - 1| ≤ 0.00176
--
-- /-- No square root, reciprocal square root, reciprocal or division instructions (any width,
-- scalar or packed); no memory accesses besides the final `ret`; no calls; at most 16
-- instructions in total. Anything else Kraken models is allowed. -/
-- def Frugal (p : Program) : Prop :=
--   p.instructionCount ≤ 16 ∧ ∀ i ∈ p.instructions, i.isFrugal

def rsqrt_prototype : Float32 → Float32 := fun x => x

def rsqrt_prog : Program := ⸨prog|
rsqrt:
  # Stand-in: the argument, in xmm0, is returned unchanged.
  ret⸩

theorem rsqrt_spec : AsmExternal.Implements rsqrt_prog "rsqrt" rsqrt_prototype := by
  -- Stand-in: not a proof.
  sorry

@[asm_extern rsqrt_spec] def rsqrt := rsqrt_prototype

theorem rsqrt_accurate : Accurate rsqrt := by
  -- Stand-in: not a proof, and the statement is false for this routine.
  sorry

theorem rsqrt_frugal : Frugal rsqrt_prog := by
  -- Stand-in: not a proof.
  sorry
