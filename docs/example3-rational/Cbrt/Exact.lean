-- RATIONAL FORM, KEPT FOR COMPARISON, NOT USED. The form of `Challenge/Cbrt/Exact.lean` with the
-- contracts in exact rational arithmetic (`Challenge.Contract`), the one of the runs at the tag
-- `challenge-run-1`. It lives under `docs/`, outside the agent's snapshot, and nothing builds it
-- (`tests/challenge/other-form.sh` checks it). `Challenge.ieeeCbrt_eq`
-- (`Challenge/ContractReal.lean`) proves its `ieeeCbrt` equal to the one of
-- `Challenge.ContractReal`.
/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternal
import Challenge.Contract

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

-- `ieeeCbrt` is defined in `Challenge.Contract`, which the checker owns. Every finite `Float32`
-- has an exact rational value, `Float32.toRat?` (`Challenge.Value`), and `roundNearestEvenCut`
-- (`Challenge.Round`) rounds a real number, given by its rational cuts, to nearest binary32 with
-- ties to even:
--
-- /-- The cube root, correctly rounded to nearest binary32 with ties to even.
-- * `±0 ↦ ±0` and `±∞ ↦ ±∞`, keeping the sign;
-- * `NaN ↦ NaN`;
-- * every other `x`, including negative and subnormal ones, has a value `v ≠ 0`, and maps to the
--   real `y` with `y³ = v` rounded to nearest, ties to even. That `y` is given by its cuts
--   `q ↦ q³ < v` and `q ↦ v < q³`. -/
-- def ieeeCbrt (x : Float32) : Float32 :=
--   match x.toRat? with
--   | none => x
--   | some v => if v = 0 then x else roundNearestEvenCut (fun q => q ^ 3 < v) (fun q => v < q ^ 3)

open Challenge

def cbrt_prototype : Float32 → Float32 := sorry
def cbrt_prog : Program := sorry
theorem cbrt_spec : AsmExternal.ImplementsFloat cbrt_prog "cbrt" cbrt_prototype := sorry
@[asm_extern cbrt_spec] def cbrt := cbrt_prototype

theorem cbrt_correct : ∀ x : Float32, cbrt x = ieeeCbrt x := sorry
