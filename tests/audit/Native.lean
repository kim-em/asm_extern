/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
/-! Audit fixture (native check): a proof by native evaluation. `run.sh` writes the tactic in
place of `NATIVE_TACTIC` when it copies this file, so that the repository never contains it. -/

theorem fixture_native : 2 ^ 10 = 1024 := by NATIVE_TACTIC
