/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Kraken.X64.Parser
public meta import Kraken.X64.Parser

/-!
# `include_asm "file.S"`

Like Kraken's `include_x64`, but resolves the path relative to the Lean source file (rather than
the working directory), so it also works when the package is built as a dependency.

Lake does not know the Lean file reads `file.S`. To rebuild when it changes, declare it as an input
of the library, e.g. `input_file foo_S where path := "MyLib/foo.S"` together with
`needs := #[foo_S]` on the `lean_lib`.
-/

open Lean Elab Term

public section

namespace AsmExternal

/-- The Kraken x64 program in `file.S` (relative to the current Lean file), with assembler
directives (`.globl`, `.type`, …) stripped. -/
elab "include_asm " path:str : term => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let file := dir / path.getString
  let content ← match ← (IO.FS.readFile file).toBaseIO with
    | .ok content => pure content
    | .error e => throwErrorAt path "include_asm: {e}"
  withRef path <| Kraken.X64.Parser.elabX64 (Kraken.Parser.stripDirectives content)

end AsmExternal
