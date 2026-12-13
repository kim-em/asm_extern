/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
/-! Audit fixture (sorry check): a proof by `sorry` outside the allowed files. -/

theorem fixture_unproved : 1 + 1 = 2 := sorry
