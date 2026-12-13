/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Challenge.Contract

/-! # Relaxed contracts for the completed fixture

The fixture in `tests/challenge/` fills in the setup files with routines that are not solutions,
proved against these weaker statements instead of `Accurate` and `ieeeCbrt` (`Frugal` is kept).
`lake exe check --fixture` checks it exactly as it checks a solution, with these statements. -/

@[expose] public section

namespace ChallengeFixture

open Challenge

/-- `Accurate` with the bound `1` instead of `ε`, required only on inputs with value in `[1, 4]`.
The output must still be positive and finite on every positive normal input. -/
def AccurateRelaxed (f : Float32 → Float32) : Prop :=
  ∀ x : Float32, x.isPositiveNormal →
    ∃ v y : Rat, x.toRat? = some v ∧ (f x).toRat? = some y ∧ 0 < y ∧
      (1 ≤ v → v ≤ 4 → (1 - 1) ^ 2 ≤ y ^ 2 * v ∧ y ^ 2 * v ≤ (1 + 1) ^ 2)

/-- `f` agrees with `ieeeCbrt` on `±0`, `±∞` and NaN. -/
def CbrtRelaxed (f : Float32 → Float32) : Prop :=
  ∀ x : Float32, (x.toRat? = none ∨ x.toRat? = some 0) → f x = ieeeCbrt x

end ChallengeFixture
