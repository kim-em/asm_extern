/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake
open Lake DSL

/-! The `asm_extern` manual, a Verso document. `lake exe manual` writes the HTML to `_out/`. -/

package asm_extern_manual where
  -- Applies to the manual's own modules only, as `asm_extern`'s setting applies to its own.
  leanOptions := #[⟨`warningAsError, true⟩]

require verso from git "https://github.com/leanprover/verso" @ "v4.37.0-rc2"

require asm_extern from ".."

/-! ## Files the chapters read

The `sourceFile`, `highlightedFile` and `leanFile` blocks read these files while a chapter is
elaborated. Each is declared here and listed in `needs`, so a change to one rebuilds the chapters.
A block that reads a file not declared here is an error (`Manual.FileListing.requireInput`). -/

input_file challenge_rsqrt_fast where
  path := "../Challenge/RSqrt/Fast.lean"
  text := true

input_file challenge_cbrt_exact where
  path := "../Challenge/Cbrt/Exact.lean"
  text := true

input_file highlighted_rsqrt_fast where
  path := "highlighted/Challenge.RSqrt.Fast.json"
  text := true

input_file highlighted_cbrt_exact where
  path := "highlighted/Challenge.Cbrt.Exact.json"
  text := true

input_file placeholder_rsqrt_fast_solved where
  path := "placeholders/RSqrtFastSolved.lean"
  text := true

input_file downstream_main where
  path := "../tests/downstream/Main.lean"
  text := true

input_file downstream_xor where
  path := "../tests/downstream/MyLib/Xor.lean"
  text := true

lean_lib Manual where
  needs := #[challenge_rsqrt_fast, challenge_cbrt_exact, highlighted_rsqrt_fast,
    highlighted_cbrt_exact, placeholder_rsqrt_fast_solved, downstream_main, downstream_xor]

@[default_target] lean_exe manual where
  root := `Main
