/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Challenge.Value
public import Challenge.Round
public import Kraken.X64.Syntax

/-! # The contracts of example 3

These are the frozen definitions that the checker owns. They are stated in exact rational
arithmetic: every finite binary32 has a rational value (`Float32.toRat?`).
-/

@[expose] public section

namespace Challenge

/-! ## The correctly rounded cube root -/

/-- The cube root, correctly rounded to nearest binary32 with ties to even.
* `±0 ↦ ±0` and `±∞ ↦ ±∞`, keeping the sign;
* `NaN ↦ NaN`;
* every other `x`, including negative and subnormal ones, has a value `v ≠ 0`, and maps to the
  real `y` with `y³ = v` rounded to nearest, ties to even. That `y` is given by its cuts
  `q ↦ q³ < v` and `q ↦ v < q³`. -/
def ieeeCbrt (x : Float32) : Float32 :=
  match x.toRat? with
  | none => x
  | some v => if v = 0 then x else roundNearestEvenCut (fun q => q ^ 3 < v) (fun q => v < q ^ 3)

/-! ## The accuracy of the inverse square root -/

/-- The bound on the relative error: `0.00176`. -/
def ε : Rat := 176 / 100000

/-- On positive normal inputs, the output is positive and finite, with relative error at most `ε`.

For `x, y > 0`, `(1 - ε)² ≤ y² · x ≤ (1 + ε)²` is the rational form of
`|y · √x - 1| ≤ ε`, that is, of `y` approximating `1/√x` with relative error at most `ε`.
A later version restates it with real numbers. -/
def Accurate (f : Float32 → Float32) : Prop :=
  ∀ x : Float32, x.isPositiveNormal →
    ∃ v y : Rat, x.toRat? = some v ∧ (f x).toRat? = some y ∧ 0 < y ∧
      (1 - ε) ^ 2 ≤ y ^ 2 * v ∧ y ^ 2 * v ≤ (1 + ε) ^ 2

/-! ## The resource rules of the inverse square root -/

/-- No square root, reciprocal square root, reciprocal or division instructions (any width,
scalar or packed); no memory accesses besides the final `ret`; no calls; at most 16
instructions in total. Anything else Kraken models is allowed.

TODO(milestone 5): this needs the SSE instruction constructors of the float milestone. Until
they land it is `False`, so that nothing can be proved against it. -/
def Frugal (_p : _root_.Program) : Prop := False

end Challenge

/-! ## Sanity checks -/

namespace Challenge.Checks

example : ieeeCbrt 8 = 2 := by decide +kernel
example : ieeeCbrt (-27) = -3 := by decide +kernel
example : ieeeCbrt 1 = 1 := by decide +kernel
example : ieeeCbrt (-1) = -1 := by decide +kernel
example : (ieeeCbrt 0).toBits = 0x00000000 := by decide +kernel
example : (ieeeCbrt (-0)).toBits = 0x80000000 := by decide +kernel
example : ieeeCbrt (1 / 8) = 1 / 2 := by decide +kernel
example : (ieeeCbrt (Float32.ofBits 0x7f800000)).toBits = 0x7f800000 := by decide +kernel
example : (ieeeCbrt (Float32.ofBits 0xff800000)).toBits = 0xff800000 := by decide +kernel
example : (ieeeCbrt (Float32.ofBits 0x7fc00000)).isNaN := by decide +kernel
-- `2^-147` is subnormal, and its cube root is `2^-49`.
example : (ieeeCbrt (Float32.ofBits 0x00000004)).toBits = 0x27000000 := by decide +kernel
-- `2` has no rational cube root; the nearest binary32 to `∛2` is `0x3fa14518`.
example : (ieeeCbrt 2).toBits = 0x3fa14518 := by decide +kernel

example : Accurate (fun _ => 1) → False := by
  intro h
  have ⟨v, y, hv, hy, _, _, h2⟩ := h 4 (by decide)
  have : v = 4 := by
    have : (4 : Float32).toRat? = some 4 := by decide +kernel
    simp_all
  have : y = 1 := by
    have : (1 : Float32).toRat? = some 1 := by decide +kernel
    simp_all
  subst_vars
  revert h2
  decide +kernel

end Challenge.Checks
