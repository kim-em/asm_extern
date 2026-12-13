/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake
open Lake DSL

/-! A dependency of the image fixtures with a library named like one of theirs, `Caller`, and a C
option that the supported configuration does not allow. Only the image check sees it: the library
has no `asm_extern.o` facet. -/

package samelib where
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib Caller where
  globs := #[.submodules `SameLib]
  moreLeancArgs := #["-DSAMELIB_OPTION=1"]
