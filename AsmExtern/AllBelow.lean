/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Init

/-!
# Checking a finite range of natural numbers with `decide`

`allBelow n f` is `true` exactly when `f i` is `true` for every `i < n` (`allBelow_eq_true_iff`),
so a fact `∀ i < n, P i` with a Boolean test for `P` is proved by `decide` on `allBelow n f`.

`decide` evaluates its instance in the elaborator before the kernel checks it, and the
elaborator's evaluation of a recursion on `n` (`Nat.decidableBallLT`, or a structural recursion
`allBelow (n + 1) f = f n && allBelow n f`) nests one call per value: it exceeds the default
`maxRecDepth` at a few hundred values. `allBelow` instead splits the range in halves
(`allBlock`, structurally recursive on the number of halvings), so the nesting is the logarithm of
`n`, and ranges of tens of thousands of values check at the default `maxRecDepth`.
-/

@[expose] public section

namespace AsmExtern

/-- `allBlock f k lo`: `f i` for every `i` in `[lo, lo + 2 ^ k)`, as the two halves
`[lo, lo + 2 ^ (k - 1))` and `[lo + 2 ^ (k - 1), lo + 2 ^ k)`. -/
def allBlock (f : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => f lo
  | k + 1, lo => allBlock f k lo && allBlock f k (lo + 2 ^ k)

/-- `allBelow n f`: `f i` for every `i < n`. It checks the block `[0, 2 ^ (log₂ n + 1))`, which
contains `[0, n)`, with the test `i < n → f i`. -/
def allBelow (n : Nat) (f : Nat → Bool) : Bool :=
  allBlock (fun i => !decide (i < n) || f i) (n.log2 + 1) 0

theorem allBlock_eq_true_iff {f : Nat → Bool} {k lo : Nat} :
    allBlock f k lo = true ↔ ∀ i, lo ≤ i → i < lo + 2 ^ k → f i = true := by
  induction k generalizing lo with
  | zero =>
    simp only [allBlock, Nat.pow_zero]
    exact ⟨fun h i h1 h2 => (show i = lo by omega) ▸ h, fun h => h lo (Nat.le_refl _) (by omega)⟩
  | succ k ih =>
    simp only [allBlock, Bool.and_eq_true, ih, Nat.pow_succ]
    constructor
    · rintro ⟨h1, h2⟩ i hlo hhi
      by_cases h : i < lo + 2 ^ k
      · exact h1 i hlo h
      · exact h2 i (by omega) (by omega)
    · intro h
      exact ⟨fun i h1 h2 => h i h1 (by omega), fun i h1 h2 => h i (by omega) (by omega)⟩

/-- **The specification of `allBelow`.** -/
theorem allBelow_eq_true_iff {n : Nat} {f : Nat → Bool} :
    allBelow n f = true ↔ ∀ i < n, f i = true := by
  have hn : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  rw [allBelow, allBlock_eq_true_iff]
  constructor
  · intro h i hi
    have := h i (Nat.zero_le _) (by omega)
    simpa [hi] using this
  · intro h i _ _
    by_cases hi : i < n
    · simp [hi, h i hi]
    · simp [hi]

/-- `allBelow`, used: the fact at every `i < n`. -/
theorem of_allBelow {n : Nat} {f : Nat → Bool} (h : allBelow n f = true) {i : Nat} (hi : i < n) :
    f i = true :=
  allBelow_eq_true_iff.1 h i hi

/-- `∀ i < n, P i` from a Boolean test of `P` checked over the range. -/
theorem forall_lt_of_allBelow {n : Nat} {P : Nat → Prop} [DecidablePred P]
    (h : allBelow n (fun i => decide (P i)) = true) : ∀ i < n, P i :=
  fun _ hi => of_decide_eq_true (of_allBelow h hi)

end AsmExtern
