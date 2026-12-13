/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake
open Lake DSL System

/-! A root package that requires `Kraken` from a local checkout, `kraken` (which `run.sh`
clones), ahead of `asm_external`, so that `asm_external`'s dependency `Kraken` resolves to it.
`run.sh` puts it at another revision than the one `asm_external` pins, or changes a tracked
file: the replay must refuse it as the pinned Kraken. -/

package krakenpin where
  packagesDir := "../../.lake/packages"

require Kraken from "kraken"
require asm_external from ".." / ".."
