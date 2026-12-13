/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Challenge.Value

/-! # Rounding to nearest binary32, ties to even

A real number `r` is given by its two rational cuts: `below q ↔ q < r` and `above q ↔ r < q`.
`roundNearestEvenCut below above` is `r` rounded to binary32 as IEEE 754 round-to-nearest,
ties-to-even does it, overflowing to `±∞`.

Only the specification matters here, not efficiency, but the definition computes: the kernel can
evaluate it on concrete cuts.
-/

@[expose] public section

namespace Challenge

/-- The largest encoding `n` with `lo ≤ n < hi` and `¬ above (encodingValue n)`, assuming `lo`
has that property and the property holds on an initial segment. `fuel` bounds the number of
steps; `32` is enough for any range of encodings. -/
def lastNotAbove (above : Rat → Prop) [DecidablePred above] : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let n := (lo + hi) / 2
      if above (encodingValue n) then lastNotAbove above fuel lo n
      else lastNotAbove above fuel n hi

/-- The encoding of `+∞`. Its `encodingValue` is `2^128`. -/
def infEncoding : Nat := 0x7f800000

/-- The nonnegative encoding (at most `infEncoding`) of `r ≥ 0` rounded to nearest, ties to even.

`k` is the largest finite encoding with value at most `r`, and the result is `k` or `k + 1`,
whichever value is nearer to `r`; if they are equally near, the one with even encoding (that is,
an even significand). For `k + 1 = infEncoding` the value `2^128` takes part as if the exponent
were unbounded, which is how IEEE 754 decides overflow. -/
def roundNonneg (below above : Rat → Prop) [DecidablePred below] [DecidablePred above] : Nat :=
  let k := lastNotAbove above 32 0 infEncoding
  let a := encodingValue k
  let b := encodingValue (k + 1)
  if below ((a + b) / 2) then k + 1
  else if above ((a + b) / 2) then k
  else if k % 2 = 0 then k else k + 1

/-- The real number `r` with cuts `below q ↔ q < r` and `above q ↔ r < q`, rounded to nearest
binary32 with ties to even, overflowing to `±∞`.

The sign is handled separately: a negative `r` is rounded as `-r`, and the sign bit set. So a
negative `r` that rounds to zero gives `-0`, and `r = 0` gives `+0`. -/
def roundNearestEvenCut (below above : Rat → Prop) [DecidablePred below] [DecidablePred above] :
    Float32 :=
  if above 0 then
    Float32.ofBits (UInt32.ofNat (2 ^ 31 + roundNonneg (fun q => above (-q)) (fun q => below (-q))))
  else
    Float32.ofBits (UInt32.ofNat (roundNonneg below above))

/-- `roundNearestEvenCut` of a rational `r`, through its cuts `q < r` and `r < q`. -/
def roundRat (r : Rat) : Float32 :=
  roundNearestEvenCut (fun q => q < r) (fun q => r < q)

end Challenge

/-! ## Sanity checks -/

namespace Challenge.Checks

-- Representable rationals round to themselves.
example : (roundRat 0).toBits = 0x00000000 := by decide +kernel
example : (roundRat 1).toBits = 0x3f800000 := by decide +kernel
example : (roundRat (-27)).toBits = 0xc1d80000 := by decide +kernel
example : (roundRat (1 / 2)).toBits = 0x3f000000 := by decide +kernel
example : (roundRat (mkRat 1 (2 ^ 149))).toBits = 0x00000001 := by decide +kernel
example : (roundRat (mkRat (2 ^ 23 - 1) (2 ^ 149))).toBits = 0x007fffff := by decide +kernel
example : (roundRat (((2 ^ 24 - 1) * 2 ^ 104 : Nat) : Rat)).toBits = 0x7f7fffff := by
  decide +kernel

-- Ties go to the even neighbour: `1 + 2^-24` lies halfway between `1` and `1 + 2^-23`,
-- `1 + 3 · 2^-24` halfway between `1 + 2^-23` and `1 + 2^-22`.
example : (roundRat (1 + mkRat 1 (2 ^ 24))).toBits = 0x3f800000 := by decide +kernel
example : (roundRat (1 + mkRat 3 (2 ^ 24))).toBits = 0x3f800002 := by decide +kernel
-- Not a tie: nearest.
example : (roundRat (1 + mkRat 1 (2 ^ 25))).toBits = 0x3f800000 := by decide +kernel
example : (roundRat (1 + mkRat 3 (2 ^ 25))).toBits = 0x3f800001 := by decide +kernel
example : (roundRat (1 / 3)).toBits = 0x3eaaaaab := by decide +kernel
example : (roundRat (-1 / 3)).toBits = 0xbeaaaaab := by decide +kernel

-- Below the smallest subnormal: half of it is a tie, to `0`; just above half rounds up.
example : (roundRat (mkRat 1 (2 ^ 150))).toBits = 0x00000000 := by decide +kernel
example : (roundRat (mkRat 3 (2 ^ 151))).toBits = 0x00000001 := by decide +kernel
example : (roundRat (-mkRat 1 (2 ^ 151))).toBits = 0x80000000 := by decide +kernel

-- Overflow: `2^128 - 2^103` is halfway between the largest finite value and `2^128`, so it
-- goes to `+∞`; anything smaller stays finite.
example : (roundRat ((2 ^ 128 - 2 ^ 103 : Nat) : Rat)).toBits = 0x7f800000 := by decide +kernel
example : (roundRat ((2 ^ 128 - 2 ^ 103 - 1 : Nat) : Rat)).toBits = 0x7f7fffff := by
  decide +kernel
example : (roundRat ((2 ^ 200 : Nat) : Rat)).toBits = 0x7f800000 := by decide +kernel
example : (roundRat (-((2 ^ 200 : Nat) : Rat))).toBits = 0xff800000 := by decide +kernel

end Challenge.Checks
