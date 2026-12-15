/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual

/-! # The `sourceFile` block command

`{sourceFile "Challenge/RSqrt/Fast.lean"}` shows a file of the repository verbatim, read when the
manual is built, under a caption that links to it on GitHub. The path is relative to the root of
the repository. The file is not elaborated, so it is shown as plain text: it need not build (a
challenge setup file does not, by design), and it may import packages the manual does not
depend on.

`{sourceFile "…" (commit := "<40-digit hash>") (elideOver := 4)}` shows a long Lean file in
short form. Every declaration (`def`, `theorem`, `lemma`, `abbrev`, `instance`, `example`,
`opaque`) whose body, after the line holding its `:=`, has more than `elideOver` lines is cut
down to its header, followed by one line such as `-- … 23 lines of assembly …` that links to
exactly those lines of the file on GitHub at `commit`. The count is taken from the file when the
manual is built. A body is `proof` for a theorem or lemma, `assembly` for a declaration whose
header mentions `Program`, and `code` otherwise. Short declarations are shown in full.

Declarations are found lexically, not by parsing: a declaration ends at the next line that
starts, in column 0 and outside a block comment, with a command keyword, an attribute `@[`, a
comment, or a `#` command. Assembly labels in column 0 do not end one.

Lake does not track the file: after editing it, rebuild the chapter that shows it (CI always
builds the manual from scratch). -/

open Lean
open Verso Doc Elab ArgParse Output Html
open Verso.Genre.Manual

namespace Manual.SourceFile

/-- The repository on GitHub. -/
def repoUrl : String := "https://github.com/kim-em/asm_extern"

/-! ## Finding and eliding declaration bodies -/

/-- What a displayed file is made of: verbatim text, and elided runs of lines. -/
inductive Piece where
  /-- Verbatim text, with its newlines. -/
  | text (s : String)
  /-- Lines `first` to `last` (1-based, inclusive) are elided; `indent` precedes the note. -/
  | elided (indent : String) (note : String) (first last : Nat)
deriving Repr, BEq, ToJson, FromJson, Quote

/-- Words that start a command in column 0. -/
def commandWords : List String :=
  ["def", "theorem", "lemma", "abbrev", "instance", "example", "opaque", "axiom", "structure",
   "inductive", "class", "namespace", "section", "end", "open", "import", "variable", "universe",
   "set_option", "attribute", "noncomputable", "private", "protected", "public", "partial",
   "unsafe", "meta", "macro", "macro_rules", "syntax", "elab", "elab_rules", "notation", "infix",
   "infixl", "infixr", "prefix", "postfix", "mutual", "module", "deriving", "initialize",
   "include", "omit", "export"]

/-- The declaration keywords whose bodies may be elided. -/
def declWords : List String :=
  ["def", "theorem", "lemma", "abbrev", "instance", "example", "opaque"]

/-- Modifiers that may precede a declaration keyword. -/
def modifierWords : List String :=
  ["private", "protected", "public", "noncomputable", "partial", "unsafe", "meta"]

/-- The first whitespace-separated word of `s`. -/
def firstWord (s : String) : String :=
  (s.splitOn " ").head!

/-- Drops the leading attributes `@[…]` and modifiers of a line, returning the rest. -/
partial def stripPrefix (s : String) : String :=
  let s := s.trimAsciiStart.copy
  if s.startsWith "@[" then
    match s.splitOn "]" with
    | _ :: rest@(_ :: _) => stripPrefix ("]".intercalate rest)
    | _ => s
  else if modifierWords.contains (firstWord s) then
    stripPrefix (s.drop (firstWord s).length).copy
  else s

/-- The declaration keyword that line `s` starts with, if any. -/
def declKeyword? (s : String) : Option String :=
  let w := firstWord (stripPrefix s)
  if declWords.contains w then some w else none

/-- Whether `s`, in column 0 outside a block comment, starts a new command. -/
def startsCommand (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs =>
    if c.isWhitespace then false
    else if s.startsWith "@[" || s.startsWith "/-" || s.startsWith "--" then true
    else if c == '#' then cs.head?.any Char.isAlpha
    else commandWords.contains (firstWord s)

/-- The block-comment depth after line `s`, starting at `depth`. Strings are not recognised. -/
def commentDepth (depth : Nat) (s : String) : Nat :=
  go depth s.toList
where
  go : Nat → List Char → Nat
    | d, '/' :: '-' :: cs => go (d + 1) cs
    | d + 1, '-' :: '/' :: cs => go d cs
    | 0, '-' :: '-' :: _ => 0
    | d, _ :: cs => go d cs
    | d, [] => d

/-- For each line, whether it starts a command (in column 0, outside a block comment). -/
def commandStarts (lines : Array String) : Array Bool := Id.run do
  let mut depth := 0
  let mut out := #[]
  for l in lines do
    out := out.push (depth == 0 && startsCommand l)
    depth := commentDepth depth l
  return out

/-- Whether line `s` contains `:=` before any line comment. -/
def hasAssign (s : String) : Bool :=
  (((s.splitOn "--").head!).splitOn ":=").length > 1

/-- `n` with thousands separators: `9812 ↦ "9,812"`. -/
def withCommas (n : Nat) : String :=
  let ds := (toString n).toList.reverse
  let rec go : List Char → Nat → List Char
    | [], _ => []
    | c :: cs, i => (if i > 0 && i % 3 == 0 then [',', c] else [c]) ++ go cs (i + 1)
  String.ofList (go ds 0).reverse

/-- The note that replaces `n` lines of a body of kind `kind`. -/
def note (n : Nat) (kind : String) : String :=
  s!"-- … {withCommas n} line{if n == 1 then "" else "s"} of {kind} …"

/-- `lines`, with each declaration body of more than `over` lines elided. -/
def elide (lines : Array String) (over : Nat) : Array Piece := Id.run do
  let starts := commandStarts lines
  let n := lines.size
  let mut out : Array Piece := #[]
  let mut i := 0
  -- Each pass emits line `i` or a whole declaration; the bound is only for `Id.run`.
  for _ in [0:n] do
    if i ≥ n then break
    let line := lines[i]!
    let mut handled := false
    if starts[i]! then
      if let some kw := declKeyword? line then
        -- The declaration runs to the next command, or the end of the file.
        let stop := (List.range' (i + 1) (n - (i + 1))).find? (starts[·]!) |>.getD n
        if let some j := (List.range' i (stop - i)).find? (hasAssign lines[·]!) then
          -- The body is lines `j + 1 … last`, without trailing blank lines.
          let last := (List.range' (j + 1) (stop - (j + 1))).reverse.find?
            (fun k => !lines[k]!.trimAscii.isEmpty) |>.getD j
          let count := last - j
          if count > over then
            let header := lines.extract i (j + 1)
            let kind :=
              if kw == "theorem" || kw == "lemma" then "proof"
              else if header.any (·.contains "Program") then "assembly"
              else "code"
            out := out.push (.text (String.join (header.toList.map (· ++ "\n"))))
            out := out.push (.elided "  " (note count kind) (j + 2) (last + 1))
            let tail := lines.extract (last + 1) stop
            out := out.push (.text (String.join (tail.toList.map (· ++ "\n"))))
            i := stop
            handled := true
    if !handled then
      out := out.push (.text (line ++ "\n"))
      i := i + 1
  return out

/-- Merges adjacent verbatim pieces. -/
def merge (ps : Array Piece) : Array Piece :=
  ps.foldl (init := #[]) fun acc p =>
    match acc.back?, p with
    | some (.text a), .text b => acc.pop.push (.text (a ++ b))
    | _, _ => acc.push p

/-- The lines of a file's contents (a final newline does not start another line). -/
def splitLines (s : String) : Array String :=
  let ls := (s.splitOn "\n").toArray
  if ls.back? == some "" then ls.pop else ls

#guard withCommas 9812 == "9,812" && withCommas 23 == "23" && withCommas 1234567 == "1,234,567"

#guard
  let src := "import Foo\n\n/-- A doc\ncomment. -/\ndef p : Program := ⸨prog|\nf:\n  nop\n  ret⸩\n\n\
    theorem t : True := by\n  skip\n  trivial\n@[simp] def short := 1\n"
  merge (elide (splitLines src) 1) ==
    #[.text "import Foo\n\n/-- A doc\ncomment. -/\ndef p : Program := ⸨prog|\n",
      .elided "  " "-- … 3 lines of assembly …" 6 8,
      .text "\ntheorem t : True := by\n",
      .elided "  " "-- … 2 lines of proof …" 11 12,
      .text "@[simp] def short := 1\n"]

/-! ## The block -/

/-- The arguments of `sourceFile`. -/
structure Config where
  path : String
  commit : Option String
  elideOver : Option Nat

instance : FromArgs Config DocElabM where
  fromArgs :=
    Config.mk <$> .positional `path .string <*> .named `commit .string true
      <*> .named `elideOver .nat true

/-- The style sheet, added once to every page. Like `chat`'s, it follows the page's
`color-scheme`. -/
def css : String := r#"
.source-file {
  margin: var(--verso--box-vertical-margin, 1.5rem) 0;
}
.source-file figcaption {
  font-size: 0.9rem;
  margin-bottom: 0.25rem;
}
.source-file pre {
  padding: 0.75rem;
  border: 1px solid #d0d0d0;
  border-color: light-dark(#d0d0d0, #55555c);
  border-radius: 0.3rem;
  margin: 0;
}
.source-file a.elision {
  color: #4b4b52;
  color: light-dark(#4b4b52, #c2c2c8);
  font-style: italic;
  text-decoration: underline dotted;
}
.source-file a.elision:hover {
  text-decoration: underline solid;
}
"#

-- A source file, verbatim or with elisions; see the module documentation.
block_extension Block.sourceFile (path url : String) (pieces : Array (Piece × Option String)) where
  data := Json.arr #[.str path, .str url, toJson pieces]
  traverse _ _ _ := pure none
  toTeX := none
  extraCss := [css]
  toHtml :=
    open Verso.Output.Html in
    some fun _ _ _ data _ => do
      let .arr #[.str path, .str url, piecesJson] := data
        | Verso.reportError s!"sourceFile: malformed data {data.compress}"; pure .empty
      let .ok (pieces : Array (Piece × Option String)) := fromJson? piecesJson
        | Verso.reportError s!"sourceFile: malformed pieces {piecesJson.compress}"; pure .empty
      let body : Array Html := pieces.map fun
        | (.text s, _) => .text s
        | (.elided indent note _ _, href) =>
          let href := href.getD url
          html%{{indent}<a class="elision" href={href}>{note}</a>{"\n"}}
      pure html%{
        <figure class="source-file">
          <figcaption><a href={url}><code>{path}</code></a></figcaption>
          <pre>{body}</pre>
        </figure>
      }

/-- The root of the repository: the nearest directory above the current file that has
`manual/lakefile.lean`. -/
def repoRoot : DocElabM System.FilePath := do
  let file ← IO.FS.realPath (← getFileName)
  let mut dir := file.parent
  for _ in [0:64] do
    let some d := dir | break
    if ← (d / "manual" / "lakefile.lean").pathExists then return d
    dir := d.parent
  throwError "sourceFile: no repository root (a directory with `manual/lakefile.lean`) above {file}"

/-- Shows a file of the repository; see the module documentation. -/
@[block_command]
def sourceFile : BlockCommandOf Config
  | cfg => do
    let path : System.FilePath := cfg.path
    if path.isAbsolute || path.components.contains ".." then
      throwError "sourceFile: expected a path inside the repository, got {cfg.path}"
    let file := (← repoRoot) / path
    unless ← file.pathExists do throwError "sourceFile: {file} does not exist"
    let contents ← IO.FS.readFile file
    let lines := splitLines contents
    let pieces ← match cfg.elideOver with
      | none => pure #[Piece.text (String.join (lines.toList.map (· ++ "\n")))]
      | some over => pure (merge (elide lines over))
    let rev ← match cfg.commit, cfg.elideOver with
      | some c, _ =>
        unless c.length == 40 && c.all (fun ch => ch.isDigit || ('a' ≤ ch && ch ≤ 'f')) do
          throwError "sourceFile: `commit` must be a full 40-digit commit hash, got {c}"
        pure c
      | none, some _ => throwError "sourceFile: elisions link to a pinned commit; give `commit`"
      | none, none => pure "main"
    let url := s!"{repoUrl}/blob/{rev}/{cfg.path}"
    let pieces := pieces.map fun
      | p@(.elided _ _ a b) => (p, some s!"{url}#L{a}-L{b}")
      | p => (p, none)
    ``(Verso.Doc.Block.other (Block.sourceFile $(quote cfg.path) $(quote url) $(quote pieces)) #[])

/-! ## A file with its highlighting from the build

`{highlightedFile "Challenge/RSqrt/Fast.lean" "manual/highlighted/Challenge.RSqrt.Fast.json"}`
shows a Lean file of the repository with the highlighting, hovers and messages that SubVerso's
`subverso-extract-mod` recorded when it elaborated the module in its own package
(`manual/highlighted/generate.sh`), for a module the manual cannot import (the challenge's setup
files need Mathlib). The block checks that
the recorded text is the file, byte for byte, so the display is the file as it is now. -/

-- A file shown with recorded highlighting, under a caption that links to it.
block_extension Block.highlightedFile (path url : String) where
  data := Json.arr #[.str path, .str url]
  traverse _ _ _ := pure none
  toTeX := none
  extraCss := [css]
  toHtml :=
    open Verso.Output.Html in
    some fun _ goB _ data blocks => do
      let .arr #[.str path, .str url] := data
        | Verso.reportError s!"highlightedFile: malformed data {data.compress}"; pure .empty
      pure html%{
        <figure class="source-file">
          <figcaption><a href={url}><code>{path}</code></a></figcaption>
          {← blocks.mapM goB}
        </figure>
      }

/-- The arguments of `highlightedFile`: the file and its recorded highlighting. -/
structure HighlightedConfig where
  path : String
  json : String

instance : FromArgs HighlightedConfig DocElabM where
  fromArgs := HighlightedConfig.mk <$> .positional `path .string <*> .positional `json .string

/-- Shows a file with its recorded highlighting; see above. -/
@[block_command]
def highlightedFile : BlockCommandOf HighlightedConfig
  | cfg => do
    for p in [cfg.path, cfg.json] do
      let fp : System.FilePath := p
      if fp.isAbsolute || fp.components.contains ".." then
        throwError "highlightedFile: expected a path inside the repository, got {p}"
    let root ← repoRoot
    let contents ← IO.FS.readFile (root / cfg.path)
    let json ← match Json.parse (← IO.FS.readFile (root / cfg.json)) with
      | .ok j => pure j
      | .error e => throwError "highlightedFile: {cfg.json} is not JSON: {e}"
    let mod ← match SubVerso.Module.Module.fromJson? json with
      | .ok m => pure m
      | .error e => throwError "highlightedFile: {cfg.json} is not a highlighted module: {e}"
    let hl := SubVerso.Highlighting.Highlighted.seq (mod.items.map (·.code))
    unless hl.toString == contents do
      throwError "highlightedFile: {cfg.json} does not record the current {cfg.path}; regenerate \
        it with manual/highlighted/generate.sh"
    let url := s!"{repoUrl}/blob/main/{cfg.path}"
    ``(Verso.Doc.Block.other (Block.highlightedFile $(quote cfg.path) $(quote url))
        #[Verso.Doc.Block.other
          (Verso.Genre.Manual.InlineLean.Block.lean (SubVerso.Highlighting.hlFromExport! $(quote (SubVerso.Highlighting.hlToExport hl))))
          #[]])

end Manual.SourceFile
