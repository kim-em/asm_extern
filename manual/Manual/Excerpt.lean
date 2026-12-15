/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual

/-! # The `leanExcerpt` code block

`` ```leanExcerpt "asm" `` elaborates its contents like a `lean` block, but shows only the lines
between `-- ANCHOR: asm` and `-- ANCHOR_END: asm`, with their highlighting and hovers. It shows
part of a declaration, such as the assembly of a `⸨prog| … ⸩` program without the `def` around
it. As with `lean -keep`, the declarations stay in scope for later blocks. -/

open Lean
open Verso Doc Elab ArgParse
open Verso.Genre.Manual
open Verso.Genre.Manual.InlineLean
open SubVerso.Highlighting

namespace Manual.Excerpt

/-- The arguments of `leanExcerpt`: the anchor to show. -/
structure Config where
  anchor : String

instance : FromArgs Config DocElabM where
  fromArgs := Config.mk <$> .positional `anchor .string

/-- Elaborates the block and shows the lines of one anchor; see the module documentation. -/
@[code_block]
def leanExcerpt : CodeBlockExpanderOf Config
  | cfg, str => do
    let config : LeanBlockConfig :=
      { «show» := true, keep := true, name := none, error := false, fresh := false }
    elabCommands config str fun _ hls _ => do
      let examples ← match hls.anchored (proofStates := false) with
        | .ok e => pure e
        | .error e => throwErrorAt str "leanExcerpt: {e}"
      let some hl := examples.anchors[cfg.anchor]?
        | throwErrorAt str "leanExcerpt: no anchor {cfg.anchor}"
      ``(Verso.Doc.Block.other
          (Verso.Genre.Manual.InlineLean.Block.lean $(quote hl) (some $(quote (← getFileName))))
          #[Verso.Doc.Block.code $(quote hl.toString)])

end Manual.Excerpt
