/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual
import Manual.Imports

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Checking concrete numeric facts cheaply" =>
%%%
tag := "numeric-facts"
file := "numeric-facts"
%%%

```lean -show
open AsmExtern
namespace Manual.NumericFacts
```

Float proofs often end in concrete facts: that a rational number is below a bound, or that a
test holds for every value in a range. The kernel checks them by evaluation, and how a fact is
stated decides what it costs.

*Compare in `ℕ`, not in `ℚ`.* A comparison in `ℚ` such as `(a / b : ℚ) ≤ m * 2 ^ e` makes the
kernel normalize each quotient through `ℚ`'s field structure. Cross-multiplied, it is a
comparison of natural numbers, which the kernel decides with GMP arithmetic. `MathlibFloat`
(`mathlib/MathlibFloat/Data/Nat/Cast/CrossMul.lean`) proves the translations once, in any ordered
field (so for `ℚ` and `ℝ`): `Nat.cast_div_le_cast_div_iff` and `Nat.cast_div_lt_cast_div_iff`
for `a / b` against `c / d`, `Nat.cast_div_le_cast_mul_two_zpow_iff` and its relatives for
`a / b` against `m * 2 ^ e` with an integer exponent `e`, `Int.cast_div_le_cast_div_iff` for
integer numerators, and `Rat.mkRat_le_mkRat_iff` for `mkRat`. For example:

```
example : ((1 : ℕ) / (3 : ℕ) : ℚ) ≤
    ((11 : ℕ) : ℚ) * 2 ^ (-5 : ℤ) :=
  (Nat.cast_div_le_cast_mul_two_zpow_iff
    (by decide)).2 (by decide)
```

The second `decide` checks `1 * 2 ^ 5 ≤ 11 * 2 ^ 0 * 3` in `ℕ`. As a measure: 2000 comparisons
`(a / b) * (c / d) ≤ m * 2 ^ (-149)`, with eight-digit `a` and `c`, took 5.5 s and 680 MB beyond
their imports to check in `ℚ` (by `decide +kernel`, since the elaborator's `decide` does not
reduce them), and 0.8 s and 80 MB in `ℕ`.

*Check a range with `allBelow`.* `decide` evaluates a decision procedure in the elaborator before
the kernel checks it, and the evaluation of `∀ i < n, P i` nests one call per value, so it
exceeds the default `maxRecDepth` at a few hundred values. `AsmExtern.allBelow n f` checks
`f i` for every `i < n` by halving the range, with a nesting depth of about `log₂ n`, and
`forall_lt_of_allBelow` turns it into the statement:

```lean
example : ∀ i < 5000, (3 * i + 1) % 3 = 1 :=
  forall_lt_of_allBelow (by decide)
```

Its specification is `allBelow_eq_true_iff : allBelow n f = true ↔ ∀ i < n, f i = true`.

*Keep large powers symbolic.* A literal power such as `2 ^ 1024` has an exponent above
`exponentiation.threshold`, and a comparison `r < 2 ^ n` of real numbers that is reduced during
elaboration (for example by `exact h` with `h` of the same type) evaluates the power, which
exceeds `maxRecDepth` for `n` as small as 100. `MathlibFloat` states the ends of the range with
the irreducible exponents `Float.emax` and `Float32.emax`, as in
`Real.toNearestFloat_isFinite_iff : (toNearestFloat r).IsFinite ↔ |r| < 2 ^ (Float.emax + 1) -
2 ^ (Float.emax - 53)`; `Float.emax_eq` and `Float32.emax_eq` give their values where a proof
needs them.

```lean -show
end Manual.NumericFacts
```
