/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.AllBelow

/-! # `allBelow`: a finite range by `decide`, at the default `maxRecDepth`

The direct `decide` of `∀ i < n, P i` exceeds the default `maxRecDepth` at a few hundred values;
`allBelow` checks thousands. -/

open AsmExtern

/-! The direct form, for comparison. -/

/--
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
example : ∀ i < 1000, (3 * i + 1) % 3 = 1 := by decide

example : allBelow 5000 (fun i => (3 * i + 1) % 3 == 1) = true := by decide

example : ∀ i < 5000, (3 * i + 1) % 3 = 1 := forall_lt_of_allBelow (by decide)

/-- `2 ^ 14` values: the bits of `i` above bit 13 are zero. -/
example : ∀ i < 2 ^ 14, i >>> 14 = 0 := forall_lt_of_allBelow (by decide)

/-- The ends of the range: the empty range, one value, a power of two, and the last value. -/
example : allBelow 0 (fun _ => false) = true := by decide
example : allBelow 1 (· == 0) = true := by decide
example : allBelow 1024 (· < 1024) = true := by decide
example : allBelow 1025 (· < 1024) = false := by decide
example : allBelow 10 (· < 9) = false := by decide
example : allBelow 10 (· < 10) = true := by decide

/-- The values at or above `n` that the block covers are not tested. -/
example : allBelow 5 (fun i => i < 5) = true := by decide
