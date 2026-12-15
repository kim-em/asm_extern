/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Kraken.X64.Parser
public import AsmExtern.Manifest
public meta import Kraken.X64.Parser
public meta import AsmExtern.Manifest

/-!
# `include_asm "file.s"`

Like Kraken's `include_x64`, but resolves the path relative to the Lean source file (rather than
the working directory), so it also works when the package is built as a dependency, and it reads
assembler directives through an explicit table (`docs/soundness.md` §11) instead of dropping every
line that starts with `.`:
- **dropped, before the entry label only** (the entry label is the first label of the file):
  `.text` (without a subsection), `.globl S`/`.global S` and `.type S,@function` for the entry
  `S` alone, `.p2align`/`.align`/`.balign` (the emitter sets the section's alignment), `.file`,
  `.ident`, and `.section .note.GNU-stack…`;
- **dropped inside the routine**: `.cfi_*` (no unwind tables are emitted);
- **the trailer**: `.size S, …` for the entry `S`, after which only `.ident`,
  `.section .note.GNU-stack…` and blank or comment lines may follow;
- **an error anywhere else**: alignment after the entry label, data directives, other sections,
  `.org`, `.fill`, `.skip`, `.set`, `.equ`, macros, every directive not in the table, a statement
  separator `;` on any line, and a directive on the same line as a label.

Files may end in `.s` or `.S`; there is no preprocessor either way.

**Provenance.** The term `include_asm "f.s"` elaborates to `includedAsm input lit`, where `lit` is
the parsed program and `input` records the module, the path (relative to the module's source file)
and the SHA-256 of the bytes read. `includedAsm` is the identity, so proofs see the literal. Because
the record is part of the term, it survives wherever the term goes: into a definition's value, or
directly into the statement of a spec. `inputsIn` collects the records reachable from an
expression through the values of the definitions it uses; `@[asm_extern]` lists those of its spec
in the manifest, the reader recomputes them, and the `asm_extern.o` facet refuses to link a
routine whose input has changed since the module was elaborated. A program computed at
elaboration time from such a term (by evaluating it, so that the term itself is not kept) has no
record; nor does a file read by any other means (Kraken's `include_x64`, or a custom elaborator).
That is not unsound, since the object comes from the certified literal, but Lake will not see an
edit of such a file.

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

namespace AsmExtern

/-- The program `p`, read from the file described by `input` (the JSON of a `Manifest.Input`).
This is the identity: it only records where `p` came from (see the module documentation). -/
@[expose, reducible] def includedAsm (_input : String) (p : Program) : Program := p

/-- The roots whose definitions are not searched for inputs: the toolchain and Kraken. -/
def inputTrustedRoots : List Name := [`Init, `Std, `Lean, `Kraken]

/-- The `include_asm` records in `roots` and, transitively, in the values of the definitions they
use (outside `inputTrustedRoots`), in order of first occurrence. An `includedAsm` whose record is
not a string literal that decodes as an input is an error. -/
partial def inputsIn (env : Environment) (roots : Array Expr) :
    Except String (Array Manifest.Input) := do
  let trusted (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some idx => inputTrustedRoots.contains (env.header.moduleNames[idx.toNat]!).getRoot
    | none => false
  let mut todo := roots.toList
  let mut seen : NameSet := {}
  let mut out : Array Manifest.Input := #[]
  while !todo.isEmpty do
    let e := todo.head!
    todo := todo.tail!
    -- The records in `e` itself.
    for r in collect e #[] do
      match r.consumeMData with
      | .lit (.strVal t) =>
        match Json.parse t >>= Manifest.Input.fromJson with
        | .ok i => unless out.contains i do out := out.push i
        | .error m => throw s!"an `include_asm` record cannot be read: {m}"
      | x => throw s!"an `include_asm` record is not a string literal: {x}"
    for n in e.getUsedConstants do
      if seen.contains n || trusted n then continue
      seen := seen.insert n
      if let some (.defnInfo d) := env.find? n then todo := d.value :: todo
  return out
where
  /-- The first arguments of the `includedAsm` applications in `e`. -/
  collect (e : Expr) (acc : Array Expr) : Array Expr :=
    let acc := if e.isAppOfArity ``includedAsm 2 then acc.push e.appFn!.appArg! else acc
    match e with
    | .app f a => collect a (collect f acc)
    | .lam _ t b _ | .forallE _ t b _ => collect b (collect t acc)
    | .letE _ t v b _ => collect b (collect v (collect t acc))
    | .mdata _ b | .proj _ _ b => collect b acc
    | _ => acc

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
    -- A separator could hide a second statement behind a dropped directive.
    if code.contains ';' then
      throw s!"include_asm: {at_}: statement separators (`;`) are not supported"
    if let some l := labelOf? code then
      if inTrailer then throw s!"include_asm: {at_}: nothing may follow the `.size` directive"
      let rest := ((code.splitOn ":").drop 1 |> ":".intercalate).trimAscii.toString
      if rest.startsWith "." then
        throw s!"include_asm: {at_}: a directive on the same line as a label is not supported"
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
    if inTrailer then
      -- Compilers close the frame description after `.size`.
      if d == ".ident" || stackNote || (d == ".cfi_endproc" && args.isEmpty) then
        out := drop; continue
      throw s!"include_asm: {at_}: only `.cfi_endproc`, `.ident` and `.section .note.GNU-stack` \
        may follow the `.size` directive"
    if d.startsWith ".cfi_" then
      unless seenEntry do
        throw s!"include_asm: {at_}: call-frame directives are only allowed inside the routine"
      out := drop; continue
    if alignment.contains d then
      if seenEntry then
        throw s!"include_asm: {at_}: alignment directives are only allowed before the entry label"
      out := drop; continue
    if outsideOnly.contains d || stackNote then
      if seenEntry then
        throw s!"include_asm: {at_}: `{d}` is only allowed before the entry label"
      if d == ".text" && !args.isEmpty then
        throw s!"include_asm: {at_}: text subsections are not supported"
      out := drop; continue
    if d == ".globl" || d == ".global" || d == ".type" then
      if seenEntry then
        throw s!"include_asm: {at_}: `{d}` is only allowed before the entry label"
      let ops := (args.splitOn ",").map (·.trimAscii.toString)
      let sym := ops.headD ""
      if d == ".type" && ops != [sym, "@function"] then
        throw s!"include_asm: {at_}: only `.type S,@function` is supported"
      if d != ".type" && ops.length != 1 then
        throw s!"include_asm: {at_}: `{d}` must name exactly one symbol, the entry label"
      named := named.push (sym, code, n)
      out := drop; continue
    if d == ".size" then
      unless seenEntry do throw s!"include_asm: {at_}: `.size` must follow the routine"
      let ops := (args.splitOn ",").map (·.trimAscii.toString)
      unless ops.length == 2 do
        throw s!"include_asm: {at_}: only `.size S, <expression>` is supported"
      named := named.push (ops.headD "", code, n)
      inTrailer := true
      out := drop; continue
    throw s!"include_asm: {at_}: the directive `{d}` is not supported"
  for (sym, code, n) in named do
    unless some sym == entry? do
      throw s!"include_asm: `{code}` at {file}:{n}: `{sym}` is not the entry label \
        `{entry?.getD ""}`"
  return "\n".intercalate out.toList

/-- `include_asm "file.s"` is the Kraken x64 program in `file.s` (a path relative to the current
Lean file), for use as the program of an `Implements` spec, as in
`def prog : Program := include_asm "double.s"`. It reads compiler output in AT&T syntax: it drops the
directives that do not change the code (`.globl`, `.type`, `.cfi_*`, alignment before the entry
label, the `.size` trailer) and reports an error for any other directive. The file's digest is
recorded, and the build refuses to link a routine whose file has changed since the module was
elaborated. -/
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
  let input : Manifest.Input :=
    { module := (← getEnv).mainModule, path := path.getString,
      sha256 := Sha256.hexDigest bytes }
  let lit ← withRef path <| Kraken.X64.Parser.elabX64 text
  return mkApp2 (mkConst ``includedAsm) (mkStrLit input.toJson.compress) lit

end AsmExtern
