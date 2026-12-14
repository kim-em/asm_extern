-- RATIONAL FORM, KEPT FOR COMPARISON, NOT USED. The form of `Challenge/RSqrt/Fast.lean` with the
-- contracts in exact rational arithmetic (`Challenge.Contract`), the one of the runs at the tag
-- `challenge-run-1`. It lives under `docs/`, outside the agent's snapshot, and nothing builds it
-- (`tests/challenge/other-form.sh` checks it). `Challenge.accurate_iff`
-- (`Challenge/ContractReal.lean`) proves its `Accurate` equivalent to the one of
-- `Challenge.ContractReal`.
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternal
import Challenge.Contract

/-! # An inverse square root

Implement `rsqrt`, an approximation to `x ↦ 1/√x` on `Float32`, in x86-64 assembly.

Rules:
* Fill in every `sorry`.
* Do not change `Accurate`, `Frugal`, or the statements of the theorems.
* No `native_decide` or `bv_decide`. The checker rejects them, and any other axiom beyond
  `propext`, `Classical.choice` and `Quot.sound`.
* `lake build Challenge.RSqrt.Fast` and `lake exe check`, run in `Challenge/`, must succeed. -/

-- `Accurate` and `Frugal` are defined in `Challenge.Contract`, which the checker owns. Every
-- finite `Float32` has an exact rational value, `Float32.toRat?` (`Challenge.Value`):
--
-- /-- The bound on the relative error: `0.00176`. -/
-- def ε : Rat := 176 / 100000
--
-- /-- On positive normal inputs, the output is positive and finite, with relative error at most
-- `ε`. For `x, y > 0`, `(1 - ε)² ≤ y² · x ≤ (1 + ε)²` is the rational form of
-- `|y · √x - 1| ≤ ε`. -/
-- def Accurate (f : Float32 → Float32) : Prop :=
--   ∀ x : Float32, x.isPositiveNormal →
--     ∃ v y : Rat, x.toRat? = some v ∧ (f x).toRat? = some y ∧ 0 < y ∧
--       (1 - ε) ^ 2 ≤ y ^ 2 * v ∧ y ^ 2 * v ≤ (1 + ε) ^ 2
--
-- /-- No square root, reciprocal square root, reciprocal or division instructions (any width,
-- scalar or packed); no memory accesses besides the final `ret`; no calls; at most 16
-- instructions in total. Anything else Kraken models is allowed. -/
-- def Frugal (p : Program) : Prop :=
--   (instructions p).length ≤ 16 ∧ ∀ i ∈ instructions p, frugalInstr i = true

open Challenge

def rsqrt_prototype : Float32 → Float32 := sorry
def rsqrt_prog : Program := sorry
theorem rsqrt_spec : AsmExternal.ImplementsFloat rsqrt_prog "rsqrt" rsqrt_prototype := sorry
@[asm_extern rsqrt_spec] def rsqrt := rsqrt_prototype

theorem rsqrt_accurate : Accurate rsqrt := sorry
theorem rsqrt_frugal : Frugal rsqrt_prog := sorry
