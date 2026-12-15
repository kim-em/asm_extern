/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual
import Manual

open Verso.Genre.Manual

/-- `lake exe manual` writes the multi-page HTML manual to `_out/html-multi`. -/
def config : Config where
  emitTeX := false
  emitHtmlSingle := .no
  emitHtmlMulti := .immediately
  htmlDepth := 1
  sourceLink := some "https://github.com/kim-em/asm_extern"
  issueLink := some "https://github.com/kim-em/asm_extern/issues"
  extraFilesHtml := [("transcripts", "agent/transcripts")]
  -- Wide enough that code blocks up to about 100 columns fit without scrolling.
  extraCss := {⟨":root { --verso-content-max-width: 64rem; --verso-prose-max-width: 80ch; }"⟩}

def main := manualMain (%doc Manual) (config := { config with })
