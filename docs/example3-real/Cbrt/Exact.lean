-- DRAFT, NOT YET USED. The real-number form of `Challenge/Cbrt/Exact.lean`, for when the
-- contracts switch to `toReal` (PLAN.md, milestone 6). It lives under `docs/`, outside the agent's
-- snapshot, and nothing builds it (`tests/challenge/other-form.sh` checks it). On the switch this
-- comment is deleted and the rest replaces the setup file. `Challenge.ieeeCbrt_eq`
-- (`Challenge/ContractReal.lean`) proves this `ieeeCbrt` equal to the one of `Challenge.Contract`.
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternal
import Challenge.ContractReal

/-! # A correctly rounded cube root

Implement `cbrt`, the cube root on `Float32`, correctly rounded to nearest with ties to even, in
x86-64 assembly. It must equal `ieeeCbrt` on every input.

Rules:
* Fill in every `sorry`.
* Do not change `ieeeCbrt` or the statements of the theorems.
* No `native_decide` or `bv_decide`. The checker rejects them, and any other axiom beyond
  `propext`, `Classical.choice` and `Quot.sound`.
* No calls, and no jumps out of the program. At most 1 KiB of read-only data, counted as the
  bytes of the data directives in the program, and at most 4 KiB of code, counted as encoded
  instruction bytes (immediates included), measured on the linked image, padding included.
* `lake build Challenge.Cbrt.Exact` and `lake exe check`, run in `Challenge/`, must succeed.

Target: at most 3 ns per call in throughput and at most 14 ns per call in latency on an AMD EPYC
(Zen 4), shared VM, measured with `Challenge/bench/run.sh`. For comparison, `cr_cbrtf` at CORE-MATH
e47f6991 (gcc 11.5 -O3 -march=x86-64) measures 4.4 ns and 14.7 ns there. The same `cr_cbrtf` code
ships as `cbrtf` in glibc 2.41 and later. -/

-- `ieeeCbrt` is defined in `Challenge.ContractReal`, which the checker owns.
-- `Float32.toReal` and `Float32.IsFinite` read the value and the class of a `Float32` off its
-- bits (`MathlibFloat.Data.Float32.Basic`), and `toNearestFloat32` rounds a real number to
-- nearest `Float32` with ties to even, overflowing to `±∞` (`MathlibFloat.Data.Float32.Round`):
--
-- /-- The real cube root: the unique `y` with `y ^ 3 = v`. -/
-- def cubeRoot (v : ℝ) : ℝ :=
--   if 0 ≤ v then v ^ (3⁻¹ : ℝ) else -((-v) ^ (3⁻¹ : ℝ))
--
-- /-- The cube root, correctly rounded to nearest `Float32` with ties to even.
-- * `±0 ↦ ±0` and `±∞ ↦ ±∞`, keeping the sign;
-- * `NaN ↦ NaN`;
-- * every other `x`, including negative and subnormal ones, maps to the real `y` with
--   `y ^ 3 = x.toReal`, rounded to nearest, ties to even. -/
-- def ieeeCbrt (x : Float32) : Float32 :=
--   if x.IsFinite ∧ x.toReal ≠ 0 then toNearestFloat32 (cubeRoot x.toReal) else x

open ChallengeReal

def cbrt_prototype : Float32 → Float32 := sorry
def cbrt_prog : Program := sorry
theorem cbrt_spec : AsmExternal.ImplementsFloat cbrt_prog "cbrt" cbrt_prototype := sorry
@[asm_extern cbrt_spec] def cbrt := cbrt_prototype

theorem cbrt_correct : ∀ x : Float32, cbrt x = ieeeCbrt x := sorry
