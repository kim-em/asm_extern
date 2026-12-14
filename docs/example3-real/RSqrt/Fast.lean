-- DRAFT, NOT YET USED. The real-number form of `Challenge/RSqrt/Fast.lean`, for when the
-- contracts switch to `toReal` (PLAN.md, milestone 6). It lives under `docs/`, outside the agent's
-- snapshot, and nothing builds it (`tests/challenge/other-form.sh` checks it). On the switch this
-- comment is deleted and the rest replaces the setup file. `Challenge.accurate_iff`
-- (`Challenge/ContractReal.lean`) proves this `Accurate` equivalent to the one of
-- `Challenge.Contract`.
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternal
import Challenge.ContractReal

/-! # An inverse square root

Implement `rsqrt`, an approximation to `x ↦ 1/√x` on `Float32`, in x86-64 assembly.

Rules:
* Fill in every `sorry`.
* Do not change `Accurate`, `Frugal`, or the statements of the theorems.
* No `native_decide` or `bv_decide`. The checker rejects them, and any other axiom beyond
  `propext`, `Classical.choice` and `Quot.sound`.
* `lake build Challenge.RSqrt.Fast` and `lake exe check`, run in `Challenge/`, must succeed. -/

-- `Accurate` is defined in `Challenge.ContractReal` and `Frugal` in `Challenge.Contract`,
-- which the checker owns. `Float32.toReal`, `Float32.IsFinite` and `Float32.IsPositiveNormal` read
-- the value and the class of a `Float32` off its bits (`MathlibFloat.Data.Float32.Basic`):
--
-- /-- On positive normal inputs, the output is positive and finite, with relative error at most
-- `0.00176`. -/
-- def Accurate (f : Float32 → Float32) : Prop :=
--   ∀ x : Float32, x.IsPositiveNormal →
--     (f x).IsFinite ∧ 0 < (f x).toReal ∧ |(f x).toReal * Real.sqrt x.toReal - 1| ≤ 0.00176
--
-- /-- No square root, reciprocal square root, reciprocal or division instructions (any width,
-- scalar or packed); no memory accesses besides the final `ret`; no calls; at most 16
-- instructions in total. Anything else Kraken models is allowed. -/
-- def Frugal (p : Program) : Prop :=
--   (instructions p).length ≤ 16 ∧ ∀ i ∈ instructions p, frugalInstr i = true

open ChallengeReal
open Challenge (Frugal)

def rsqrt_prototype : Float32 → Float32 := sorry
def rsqrt_prog : Program := sorry
theorem rsqrt_spec : AsmExternal.ImplementsFloat rsqrt_prog "rsqrt" rsqrt_prototype := sorry
@[asm_extern rsqrt_spec] def rsqrt := rsqrt_prototype

theorem rsqrt_accurate : Accurate rsqrt := sorry
theorem rsqrt_frugal : Frugal rsqrt_prog := sorry
