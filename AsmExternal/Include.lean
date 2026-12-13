/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Kraken.X64.Parser
public import AsmExternal.Manifest
public meta import Kraken.X64.Parser
public meta import AsmExternal.Manifest

/-!
# `include_asm "file.s"`

Like Kraken's `include_x64`, but resolves the path relative to the Lean source file (rather than
the working directory), so it also works when the package is built as a dependency, and it reads
assembler directives through an explicit table (`docs/soundness.md` §11) instead of dropping every
line that starts with `.`:
- **dropped, before the entry label only** (the entry label is the first label of the file):
  `.text`, `.globl S`/`.global S` and `.type S,@function` for the entry `S`,
  `.p2align`/`.align`/`.balign` (the emitter sets the section's alignment), `.file`, `.ident`, and
  `.section .note.GNU-stack…`;
- **dropped anywhere**: `.cfi_*` (no unwind tables are emitted);
- **the trailer**: `.size S, …` for the entry `S`, after which only `.ident`,
  `.section .note.GNU-stack…` and blank or comment lines may follow;
- **an error anywhere else**: alignment after the entry label, data directives, other sections,
  `.org`, `.fill`, `.skip`, `.set`, `.equ`, macros, and every directive not in the table.

Files may end in `.s` or `.S`; there is no preprocessor either way. Each file read is recorded,
with the SHA-256 of its bytes, for the definition being elaborated (`includeExt`). `@[asm_extern]`
lists, in its manifest, the inputs of every definition its program depends on, and the
`asm_extern.o` facet refuses to link a routine whose input has changed since the module was
elaborated.

Lake does not know that the Lean file reads `file.s`. To rebuild when it changes, add the
directory to the library's `needs`:
```
input_dir asm_sources where path := "MyLib"; filter := .extension (.mem #["s", "S"])
lean_lib MyLib where
  needs := #[asm_sources]
```
This rebuilds every module of the library when any `.s` file changes, which is coarse but correct:
Lake in this toolchain has no per-module dependency on an external file.
-/

open Lean Elab Term

public section

namespace AsmExternal

/-- A file read by `include_asm`, and the definition being elaborated when it was read. -/
structure IncludeEntry where
  decl : Name
  input : Manifest.Input
  deriving Inhabited

/-- The `include_asm` inputs recorded in each module, by definition. -/
meta initialize includeExt : SimplePersistentEnvExtension IncludeEntry (Array IncludeEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.flatten
  }

/-- The directives that the table drops before the entry label, without arguments. -/
meta def outsideOnly : List String := [".text", ".file", ".ident"]

meta def alignment : List String := [".p2align", ".align", ".balign"]

/-- The first whitespace-separated word of `s`, and the rest, trimmed. -/
meta def splitWord (s : String) : String × String :=
  let w := s.takeWhile (fun c => !c.isWhitespace) |>.toString
  (w, (s.drop w.length).trimAscii.toString)

/-- The label defined at the start of `line`, if `line` is `ident:` (possibly followed by more). -/
meta def labelOf? (line : String) : Option String :=
  match line.splitOn ":" with
  | l :: _ :: _ =>
    let l := l.trimAscii.toString
    if !l.isEmpty && Kraken.Parser.isAsmIdent l then some l else none
  | _ => none

/-- Apply the directive table to `content` (the text of `file`). Dropped lines become empty
comments, so that line numbers in Kraken's parse errors still match the file. -/
meta def filterDirectives (file : String) (content : String) : Except String String := do
  -- GNU `as` treats tabs as spaces; Kraken's parser does not accept them.
  let lines := (content.splitOn "\n").map (·.replace "\t" " ")
  -- The entry label: the first label of the file.
  let entry? := lines.findSome? fun l =>
    let code := ((l.splitOn "#").headD "").trimAscii.toString
    labelOf? code
  let mut out : Array String := #[]
  let mut seenEntry := false
  let mut inTrailer := false
  let mut named : Array (String × String × Nat) := #[]
  for h : i in [0:lines.length] do
    let line := lines[i]
    let n := i + 1
    let code := ((line.splitOn "#").headD "").trimAscii.toString
    let at_ := s!"`{code}` at {file}:{n}"
    if code.isEmpty then
      out := out.push line
      continue
    if let some l := labelOf? code then
      if inTrailer then throw s!"include_asm: {at_}: nothing may follow the `.size` directive"
      if some l == entry? then seenEntry := true
      out := out.push line
      continue
    unless code.startsWith "." do
      if inTrailer then throw s!"include_asm: {at_}: nothing may follow the `.size` directive"
      out := out.push line
      continue
    let (d, args) := splitWord code
    -- The stack note, with the section name quoted or not.
    let stackNote := d == ".section" &&
      (((args.splitOn ",").headD "").trimAscii.toString.replace "\"" "") == ".note.GNU-stack"
    let drop := out.push "#"
    if d.startsWith ".cfi_" then out := drop; continue
    if inTrailer then
      if d == ".ident" || stackNote then
        out := drop; continue
      throw s!"include_asm: {at_}: only `.ident` and `.section .note.GNU-stack` may follow the \
        `.size` directive"
    if alignment.contains d then
      if seenEntry then
        throw s!"include_asm: {at_}: alignment directives are only allowed before the entry label"
      out := drop; continue
    if outsideOnly.contains d || stackNote then
      if seenEntry then
        throw s!"include_asm: {at_}: `{d}` is only allowed before the entry label"
      out := drop; continue
    if d == ".globl" || d == ".global" || d == ".type" then
      if seenEntry then
        throw s!"include_asm: {at_}: `{d}` is only allowed before the entry label"
      let sym := ((args.splitOn ",").headD "").trimAscii.toString
      if d == ".type" && (args.splitOn ",").map (·.trimAscii.toString) != [sym, "@function"] then
        throw s!"include_asm: {at_}: only `.type S,@function` is supported"
      named := named.push (sym, code, n)
      out := drop; continue
    if d == ".size" then
      unless seenEntry do throw s!"include_asm: {at_}: `.size` must follow the routine"
      let sym := ((args.splitOn ",").headD "").trimAscii.toString
      named := named.push (sym, code, n)
      inTrailer := true
      out := drop; continue
    throw s!"include_asm: {at_}: the directive `{d}` is not supported"
  for (sym, code, n) in named do
    unless some sym == entry? do
      throw s!"include_asm: `{code}` at {file}:{n}: `{sym}` is not the entry label \
        `{entry?.getD ""}`"
  return "\n".intercalate out.toList

/-- The Kraken x64 program in `file.s` (relative to the current Lean file), read through the
directive table above. -/
elab "include_asm " path:str : term => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let file := dir / path.getString
  let bytes ← match ← (IO.FS.readBinFile file).toBaseIO with
    | .ok b => pure b
    | .error e => throwErrorAt path "include_asm: {e}"
  let some content := String.fromUTF8? bytes
    | throwErrorAt path "include_asm: {path.getString} is not valid UTF-8"
  let text ← match filterDirectives path.getString content with
    | .ok t => pure t
    | .error e => throwErrorAt path e
  if let some decl ← getDeclName? then
    let input : Manifest.Input :=
      { module := (← getEnv).mainModule, path := path.getString,
        sha256 := Sha256.hexDigest bytes }
    modifyEnv (includeExt.addEntry · { decl, input })
  withRef path <| Kraken.X64.Parser.elabX64 text

end AsmExternal
