/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake
open Lake DSL System

/-! A root package that is itself named `Kraken`. Lake resolves `asm_external`'s dependency
`Kraken` to it (a dependency is resolved to any package of the workspace with its name), so a
replay that found its base by name would use this package as the pinned Kraken. -/

package Kraken where
  packagesDir := "../../.lake/packages"

require asm_external from ".." / ".."
