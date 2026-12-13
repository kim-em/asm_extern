/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake
open Lake DSL System

/-! A package whose certificate depends on a spec that skipped kernel checking. It builds, since
the attribute cannot tell, and `lake run asm_extern_replay` must fail on it. CI runs it. -/

package asm_external_replay_fixture where
  -- Share the parent package's dependency checkouts, so that Kraken is built only once.
  packagesDir := "../../.lake/packages"

require asm_external from ".." / ".."

@[default_target] lean_lib ReplayFixtures where
  globs := #[.submodules `ReplayFixtures]
