/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual

/-! # File listings

Two code blocks show a file the reader creates, as a shaded box with the file's name on a tab
above it.

`` ```leanFile "tests/downstream/MyLib/Xor.lean" (name := "MyLib/Xor.lean") `` shows a Lean
file of the repository that a test builds. The block's contents are the file's body: everything
after its header (`module`, `import` and `public import` lines, `public section`, and blank
lines), with the copyright comment dropped. The body is elaborated like a `lean` block, in the
current scope of the chapter, so it has hovers and later blocks can use its declarations. The
header lines, which cannot be elaborated inside a document, are highlighted but not elaborated.
The block must match the file: if it does not, the build fails and shows the file's body, so the
manual cannot drift from the tested file. The tab links to the file on GitHub. Lake does not track
the file: after editing it, rebuild the chapter that shows it (CI always builds the manual from
scratch).

`` ```fileListing "lakefile.lean" `` shows its contents as a file of that name, highlighted as
Lean but not elaborated (used for lakefiles, whose commands are Lake's). -/

open Lean
open Verso Doc Elab ArgParse Output Html
open Verso.Genre.Manual
open Verso.Genre.Manual.InlineLean
open SubVerso.Highlighting

namespace Manual.FileListing

/-- The repository on GitHub. -/
def repoUrl : String := "https://github.com/kim-em/asm_extern"

/-! ## Highlighting without elaboration -/

/-- The words highlighted as keywords: Lean's header and command words, and Lake's. -/
def keywords : List String :=
  ["module", "public", "import", "section", "open", "namespace", "end", "def", "theorem", "where",
   "fun", "if", "then", "else", "do", "let", "package", "require", "from", "git", "lean_lib",
   "lean_exe", "module_data", "input_dir", "extern_lib", "target"]

/-- Whether `c` may continue an identifier (dots join the parts of a name). -/
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '\'' || c == '!'
  || c == '?'

/-- Highlights Lean source by its tokens alone: keywords, string literals, numbers, comments,
module names after `import`, and punctuation. Nothing is elaborated, so there are no hovers. -/
partial def lexLean (s : String) : Highlighted := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let str (i j : Nat) : String := String.ofList (cs.extract i j).toList
  let mut out : Array Highlighted := #[]
  let mut i := 0
  let mut afterImport := false
  while i < n do
    let c := cs[i]!
    if c == '-' && cs[i+1]? == some '-' then
      let mut j := i + 2
      while j < n && cs[j]! != '\n' do j := j + 1
      out := out.push (.token ⟨.commentDelim, "--"⟩)
      out := out.push (.token ⟨.lineComment, str (i + 2) j⟩)
      i := j
    else if c == '"' then
      let mut j := i + 1
      while j < n && cs[j]! != '"' do
        j := if cs[j]! == '\\' then j + 2 else j + 1
      let stop := min (j + 1) n
      out := out.push (.token ⟨.str (some (str (i + 1) (stop - 1))) false, str i stop⟩)
      i := stop
    else if c.isDigit then
      let mut j := i + 1
      while j < n && (cs[j]!.isAlphanum || cs[j]! == '_') do j := j + 1
      out := out.push (.token ⟨.num none none, str i j⟩)
      i := j
    else if c.isAlpha || c == '_' || c == '`' then
      let mut j := i + 1
      while j < n && isIdChar cs[j]! do j := j + 1
      let w := str i j
      if afterImport then
        out := out.push (.token ⟨.moduleName w.toName, w⟩)
        afterImport := false
      else if keywords.contains w then
        out := out.push (.token ⟨.keyword none none none, w⟩)
        afterImport := w == "import"
      else
        out := out.push (.text w)
      i := j
    else if c == '@' && cs[i+1]? == some '[' then
      out := out.push (.token ⟨.bracket none none none, "@["⟩)
      i := i + 2
    else if c == '#' && cs[i+1]? == some '[' then
      out := out.push (.token ⟨.bracket none none none, "#["⟩)
      i := i + 2
    else if c == ':' && cs[i+1]? == some '=' then
      out := out.push (.token ⟨.delim none none none, ":="⟩)
      i := i + 2
    else if c == '=' && cs[i+1]? == some '>' then
      out := out.push (.token ⟨.delim none none none, "=>"⟩)
      i := i + 2
    else if "()[]{}⟨⟩".contains c then
      out := out.push (.token ⟨.bracket none none none, c.toString⟩)
      i := i + 1
    else if c == ',' then
      out := out.push (.token ⟨.separator none none none, ","⟩)
      i := i + 1
    else if c == ':' then
      out := out.push (.token ⟨.delim none none none, ":"⟩)
      i := i + 1
    else if "/+*<>=|&^".contains c then
      out := out.push (.token ⟨.operator none none none, c.toString⟩)
      i := i + 1
    else
      out := out.push (.text c.toString)
      i := i + 1
  -- Merge adjacent text.
  let merged := out.foldl (init := #[]) fun acc h =>
    match acc.back?, h with
    | some (.text a), .text b => acc.pop.push (.text (a ++ b))
    | _, _ => acc.push h
  return .seq merged

/-! ## The box -/

/-- The style sheet, added once to every page. Like `chat`'s, it follows the page's
`color-scheme`. -/
def css : String := r#"
.file-listing {
  --file-listing-bg: #f6f6f8;
  --file-listing-bg: light-dark(#f6f6f8, #202025);
  --file-listing-border: #d4d4da;
  --file-listing-border: light-dark(#d4d4da, #4a4a52);
  --file-listing-tab-fg: #4b4b52;
  --file-listing-tab-fg: light-dark(#4b4b52, #c2c2c8);
  margin: var(--verso--box-vertical-margin, 1.5rem) 0;
}
.file-listing > .file-tab {
  display: inline-block;
  position: relative;
  z-index: 1;
  margin-bottom: -1px;
  padding: 0.15rem 0.75rem;
  background: var(--file-listing-bg);
  border: 1px solid var(--file-listing-border);
  border-bottom: 1px solid var(--file-listing-bg);
  border-radius: 0.3rem 0.3rem 0 0;
  font-family: var(--verso-code-font-family);
  font-size: 0.85rem;
  color: var(--file-listing-tab-fg);
}
.file-listing > .file-tab a {
  color: inherit;
  text-decoration: none;
}
.file-listing > .file-tab a:hover {
  text-decoration: underline;
}
.file-listing > .file-body {
  background: var(--file-listing-bg);
  border: 1px solid var(--file-listing-border);
  border-radius: 0 0.3rem 0.3rem 0.3rem;
  padding: 0.6rem 0.9rem;
  overflow-x: auto;
}
.file-listing > .file-body > .hl.lean.block {
  margin: 0;
}
"#

-- A file's listing: the name on a tab (a link to `url`, if given) above the contents.
block_extension Block.fileListing (name : String) (url : Option String) where
  data := Json.arr #[.str name, toJson url]
  traverse _ _ _ := pure none
  toTeX := none
  extraCss := [css]
  toHtml :=
    open Verso.Output.Html in
    some fun _ goB _ data blocks => do
      let .arr #[.str fileName, urlJson] := data
        | Verso.reportError s!"fileListing: malformed data {data.compress}"; pure .empty
      let url : Option String := (fromJson? urlJson).toOption.join
      let label : Html := match url with
        | some u => html%{<a href={u}>{fileName}</a>}
        | none => .text fileName
      pure html%{
        <div class="file-listing">
          <div class="file-tab">{label}</div>
          <div class="file-body">{← blocks.mapM goB}</div>
        </div>
      }

/-! ## The blocks -/

/-- The arguments of `fileListing`: the file's name. -/
structure ListingConfig where
  name : String

instance : FromArgs ListingConfig DocElabM where
  fromArgs := ListingConfig.mk <$> .positional `name .string

/-- Shows a file the reader creates, highlighted as Lean but not elaborated. -/
@[code_block]
def fileListing : CodeBlockExpanderOf ListingConfig
  | cfg, str => do
    let hls := lexLean str.getVersoCodeBlock
    ``(Verso.Doc.Block.other (Block.fileListing $(quote cfg.name) none)
        #[Verso.Doc.Block.other (Verso.Genre.Manual.InlineLean.Block.lean $(quote hls) none none)
          #[Verso.Doc.Block.code $(quote str.getVersoCodeBlock)]])

/-- The arguments of `leanFile`: the path of the file in the repository, and the name shown. -/
structure LeanFileConfig where
  path : String
  name : String

instance : FromArgs LeanFileConfig DocElabM where
  fromArgs := LeanFileConfig.mk <$> .positional `path .string <*> .named `name .string false

/-- The root of the repository: the nearest directory above the current file that has
`manual/lakefile.lean`. -/
def repoRoot : DocElabM System.FilePath := do
  let file ← IO.FS.realPath (← getFileName)
  let mut dir := file.parent
  for _ in [0:64] do
    let some d := dir | break
    if ← (d / "manual" / "lakefile.lean").pathExists then return d
    dir := d.parent
  throwError "leanFile: no repository root (a directory with `manual/lakefile.lean`) above {file}"

/-- Whether a line belongs to a file's header: blank, `module`, an import, or `public section`. -/
def isHeaderLine (l : String) : Bool :=
  let t := l.trimAscii.copy
  t.isEmpty || t == "module" || t == "public section" || t.startsWith "import " ||
    t.startsWith "public import "

/-- Splits a Lean file into its header and its body, dropping a leading copyright comment
(a block comment that is not a doc or module comment). -/
def splitFile (contents : String) : String × String := Id.run do
  let mut s := contents
  if s.startsWith "/-" && !s.startsWith "/--" && !s.startsWith "/-!" then
    match s.splitOn "-/" with
    | _ :: rest@(_ :: _) => s := "-/".intercalate rest
    | _ => pure ()
  let lines := (s.splitOn "\n").toArray
  let k := (lines.findIdx? (!isHeaderLine ·)).getD lines.size
  -- The header without the leading blank lines; trailing blank lines separate it from the body.
  let header := (lines.extract 0 k).toList.dropWhile (·.trimAscii.isEmpty)
  return ("\n".intercalate header ++ (if header.isEmpty then "" else "\n"),
    "\n".intercalate (lines.extract k lines.size).toList)

#guard splitFile "/-\nCopyright\n-/\nmodule\n\npublic import A\n\npublic section\n\ndef x := 1\n" ==
  ("module\n\npublic import A\n\npublic section\n\n", "def x := 1\n")
#guard splitFile "import A\n\ndef main := 1\n" == ("import A\n\n", "def main := 1\n")

/-- Shows a Lean file of the repository, elaborating its body; see the module documentation. -/
@[code_block]
def leanFile : CodeBlockExpanderOf LeanFileConfig
  | cfg, str => do
    let path : System.FilePath := cfg.path
    if path.isAbsolute || path.components.contains ".." then
      throwError "leanFile: expected a path inside the repository, got {cfg.path}"
    let file := (← repoRoot) / path
    unless ← file.pathExists do throwError "leanFile: {file} does not exist"
    let (header, body) := splitFile (← IO.FS.readFile file)
    let trimEnd (s : String) : String := s.dropEndWhile (·.isWhitespace) |>.copy
    unless trimEnd body == trimEnd str.getVersoCodeBlock do
      throwErrorAt str "leanFile: the block differs from the body of {cfg.path}, which is:\n\
        {body}"
    warnLongLines str
    let config : LeanBlockConfig :=
      { «show» := true, keep := true, name := none, error := false, fresh := false }
    elabCommands config str (toListing cfg header)

where
  /-- The listing of the elaborated body `hls`, with the header highlighted before it. -/
  toListing (cfg : LeanFileConfig) (header : String) (_ : Bool) (hls : Highlighted)
      (str : VersoCodeBlock) : DocElabM Term := do
      let col? := (← getRef).getPos? |>.map (← getFileMap).utf8PosToLspPos |>.map (·.character)
      let hls := match col? with
        | none => hls
        | some col => hls.deIndent col
      let hls := lexLean header ++ hls
      let url := s!"{repoUrl}/blob/main/{cfg.path}"
      ``(Verso.Doc.Block.other (Block.fileListing $(quote cfg.name) (some $(quote url)))
          #[Verso.Doc.Block.other
            (Verso.Genre.Manual.InlineLean.Block.lean $(quote hls) (some $(quote (← getFileName))))
            #[Verso.Doc.Block.code $(quote (header ++ str.getVersoCodeBlock))]])

end Manual.FileListing
