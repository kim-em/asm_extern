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
assembler directives through an explicit table instead of dropping every
line that starts with `.`:
- **dropped, before the entry label only** (the entry label is the first label of the file
  outside a `.section`): `.text` (without a subsection), `.globl S`/`.global S` and
  `.type S,@function` for the entry `S` alone, `.p2align`/`.align`/`.balign` (the emitter sets the
  section's alignment), `.file`, `.ident`, and `.section .note.GNU-stack…`;
- **dropped inside the routine**: `.cfi_*` (no unwind tables are emitted);
- **the trailer**: `.size S, …` for the entry `S`, after which only `.cfi_endproc`, `.ident`,
  `.section .note.GNU-stack…`, `.addrsig`, read-only data and blank or comment lines may follow;
- **the constants**: the data directives `.byte`, `.short`, `.value`, `.long` and `.quad` with
  integer literals, `.ascii`, `.asciz` and `.string` with string literals, and `.zero n`, with
  their labels, in a `.section .rodata` or `.rodata.*` (before or after the routine), or in the
  text section after the last instruction. They become `byteArray` and `label` directives after
  the code, in the order of the file, so that a constant pool before the routine (as clang writes
  it) also follows it. In a data section, an alignment directive becomes fill bytes (zero unless
  given) up to the next multiple of the alignment, counted from the start of the constants; the
  constants themselves start at a multiple of 16 only when a `movaps` or `movapd` reads them
  (`constAlign`). `.type L,@object` and `.size L, …` for a label `L` of the constants are
  dropped. No instruction may follow the first constant after the entry label;
- **an error anywhere else**: alignment in the text section after the entry label, data
  directives with symbolic values, writable or executable sections and every other section,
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

/-- The integer data directives and the size of their values in bytes. -/
meta def intData : List (String × Nat) :=
  [(".byte", 1), (".short", 2), (".value", 2), (".long", 4), (".quad", 8)]

/-- The string data directives, and whether each string is followed by a zero byte. -/
meta def stringData : List (String × Bool) :=
  [(".ascii", false), (".asciz", true), (".string", true)]

/-- The first whitespace-separated word of `s`, and the rest, trimmed. -/
meta def splitWord (s : String) : String × String :=
  let w := s.takeWhile (fun c => !c.isWhitespace) |>.toString
  (w, (s.drop w.length).trimAscii.toString)

/-- The code of `line`: the text before a `#` that is outside a string literal, trimmed, and
whether that text contains a `;` outside a string literal. -/
meta def codeOf (line : String) : String × Bool := Id.run do
  let mut out := ""
  let mut inStr := false
  let mut esc := false
  let mut sep := false
  for c in line.toList do
    if inStr then
      if esc then esc := false
      else if c == '\\' then esc := true
      else if c == '"' then inStr := false
    else
      if c == '#' then break
      if c == ';' then sep := true
      if c == '"' then inStr := true
    out := out.push c
  return (out.trimAscii.toString, sep)

/-- The label defined at the start of `line`, if `line` is `ident:` (possibly followed by more). -/
meta def labelOf? (line : String) : Option String :=
  match line.splitOn ":" with
  | l :: _ :: _ =>
    let l := l.trimAscii.toString
    if !l.isEmpty && Kraken.Parser.isAsmIdent l then some l else none
  | _ => none

/-- The value of the digits `ds` in base `b`, if there is at least one and all are digits of
`b`. -/
meta def digitsVal? (b : Nat) (ds : List Char) : Option Nat :=
  if ds.isEmpty then none else
  ds.foldlM (init := 0) fun n c =>
    let d? := if c.isDigit then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
      else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
      else none
    match d? with
    | some d => if d < b then some (n * b + d) else none
    | none => none

/-- An integer literal as GNU `as` reads it: an optional `-`, then `0x` or `0X` and hexadecimal
digits, `0b` or `0B` and binary digits, `0` and octal digits, or decimal digits. -/
meta def intLit? (s : String) : Option Int :=
  let (neg, cs) := match s.toList with
    | '-' :: cs => (true, cs)
    | cs => (false, cs)
  let n? := match cs with
    | '0' :: x :: ds => if x == 'x' || x == 'X' then digitsVal? 16 ds
      else if x == 'b' || x == 'B' then digitsVal? 2 ds
      else digitsVal? 8 (x :: ds)
    | ds => digitsVal? 10 ds
  n?.map fun n => if neg then -(n : Int) else n

/-- The `n` bytes of `v`, little-endian, if `v` lies in `[-2^(8n-1), 2^(8n))`. -/
meta def intBytes? (n : Nat) (v : Int) : Option (List UInt8) :=
  if -(2 ^ (8 * n - 1) : Int) ≤ v && v < 2 ^ (8 * n) then
    let u := (v % 2 ^ (8 * n)).toNat
    some ((List.range n).map fun i => (u / 2 ^ (8 * i) % 256).toUInt8)
  else none

/-- The bytes of the comma-separated string literals in `cs`, with the escapes of GNU `as`:
`\b`, `\f`, `\n`, `\r`, `\t`, `\"`, `\\`, up to three octal digits, and `\x` with hexadecimal
digits (the low eight bits of their value). Each string is followed by a zero byte if `zero`. -/
meta partial def stringBytes (zero : Bool) (cs : List Char) : Except String (Array UInt8) :=
  start cs #[]
where
  start (cs : List Char) (acc : Array UInt8) : Except String (Array UInt8) :=
    match cs.dropWhile (·.isWhitespace) with
    | '"' :: cs => body cs acc
    | _ => throw "expected a string literal"
  next (cs : List Char) (acc : Array UInt8) : Except String (Array UInt8) :=
    let acc := if zero then acc.push 0 else acc
    match cs.dropWhile (·.isWhitespace) with
    | [] => pure acc
    | ',' :: cs => start cs acc
    | _ => throw "expected `,` after a string literal"
  body (cs : List Char) (acc : Array UInt8) : Except String (Array UInt8) :=
    match cs with
    | [] => throw "unterminated string literal"
    | '"' :: cs => next cs acc
    | '\\' :: c :: cs =>
      let simple : List (Char × UInt8) :=
        [('b', 8), ('f', 12), ('n', 10), ('r', 13), ('t', 9), ('"', 34), ('\\', 92)]
      match simple.lookup c with
      | some b => body cs (acc.push b)
      | none =>
        if c == 'x' || c == 'X' then
          let ds := cs.takeWhile fun d => (digitsVal? 16 [d]).isSome
          match digitsVal? 16 ds with
          | some v => body (cs.drop ds.length) (acc.push (v % 256).toUInt8)
          | none => throw "`\\x` must be followed by hexadecimal digits"
        else
          let ds := ((c :: cs).take 3).takeWhile fun d => '0' ≤ d && d ≤ '7'
          match digitsVal? 8 ds with
          | some v => body ((c :: cs).drop ds.length) (acc.push (v % 256).toUInt8)
          | none => throw s!"the escape `\\{c}` is not supported"
    | c :: cs => body cs (acc ++ c.toString.toUTF8.data)

/-- The bytes of the data directive `d` with operands `args`, if `d` is one: `.byte`, `.short`,
`.value`, `.long` and `.quad` with comma-separated integer literals, `.ascii`, `.asciz` and
`.string` with string literals, and `.zero n`. -/
meta def dataBytes? (d args : String) : Option (Except String (List UInt8)) :=
  if let some n := intData.lookup d then some do
    let mut out := []
    for a in args.splitOn "," do
      let a := a.trimAscii.toString
      let some v := intLit? a
        | throw s!"`{a}` is not an integer literal (only literal values are supported)"
      let some bs := intBytes? n v
        | throw s!"`{a}` does not fit in {n} byte{if n == 1 then "" else "s"}"
      out := out ++ bs
    return out
  else if let some zero := stringData.lookup d then
    some ((·.toList) <$> stringBytes zero args.toList)
  else if d == ".zero" then some do
    let some n := (intLit? args).bind fun v => if 0 ≤ v then some v.toNat else none
      | throw "only `.zero n`, with `n` a nonnegative integer literal, is supported"
    return List.replicate n 0
  else none

/-- The name of the section in the operands `args` of `.section`, and its flags, unquoted. -/
meta def sectionOf (args : String) : String × String :=
  let ops := (args.splitOn ",").map fun o => o.trimAscii.toString.replace "\"" ""
  (ops.headD "", ops.getD 1 "")

/-- A read-only data section: `.rodata` or `.rodata.*`, without the flags `w` or `x`. -/
meta def isRodata (name flags : String) : Bool :=
  (name == ".rodata" || name.startsWith ".rodata.") && !flags.contains 'w' && !flags.contains 'x'

/-- The alignment in bytes that the alignment directive `d` with operands `args` asks for, and its
fill byte: `.p2align k` is `2^k` bytes, `.align n` and `.balign n` are `n` bytes (as GNU `as` reads
them on x86 ELF), a power of two at most 4096. An optional second operand is the fill byte (zero
by default); a third operand (a limit on the padding) is not supported. -/
meta def alignOf (d args : String) : Except String (Nat × UInt8) := do
  let ops := (args.splitOn ",").map (·.trimAscii.toString)
  unless 1 ≤ ops.length && ops.length ≤ 2 do
    throw "only an alignment and an optional fill byte are supported"
  let some v := (intLit? (ops.headD "")).bind fun v => if 0 ≤ v then some v.toNat else none
    | throw "the alignment must be a nonnegative integer literal"
  -- `2 ^ 13` is already too large, so a larger exponent is not computed.
  let n := if d == ".p2align" then (if v ≤ 12 then 2 ^ v else 0) else v
  unless 0 < n && n ≤ 4096 && n &&& (n - 1) == 0 do
    throw "the alignment must be a power of two of at most 4096 bytes"
  let fill ← match ops[1]? with
    | none => pure 0
    | some f => match (intLit? f).bind (intBytes? 1) with
      | some [b] => pure b
      | _ => throw s!"the fill `{f}` is not a byte"
  return (n, fill)

/-- A part of a routine's constants: a label (`.inl`) or bytes (`.inr`). -/
abbrev DataItem := String ⊕ Array UInt8

/-- `data` followed by `bs`, which are added to its last bytes if it ends in bytes. -/
meta def pushBytes (data : Array DataItem) (bs : List UInt8) : Array DataItem :=
  match data.back? with
  | some (.inr a) => data.pop.push (.inr (a ++ bs.toArray))
  | _ => data.push (.inr bs.toArray)

/-- The number of data bytes in `data`. -/
meta def dataLength (data : Array DataItem) : Nat :=
  data.foldl (init := 0) fun n d => match d with
    | .inl _ => n
    | .inr a => n + a.size

/-- Apply the directive table to `content` (the text of `file`). The result is the text for
Kraken's parser, with the dropped lines and the constants made empty comments, so that line numbers
in Kraken's parse errors still match the file, and the constants, in the order of the file. -/
meta def filterDirectives (file : String) (content : String) :
    Except String (String × Array DataItem) := do
  -- GNU `as` treats tabs as spaces; Kraken's parser does not accept them.
  let lines := (content.splitOn "\n").map (·.replace "\t" " ")
  -- The entry label: the first label of the file outside a `.section`.
  let entry? := Id.run do
    let mut inText := true
    for l in lines do
      let code := (codeOf l).1
      if let some lbl := labelOf? code then
        if inText then return some lbl
      else
        let (d, _) := splitWord code
        if d == ".section" then inText := false
        else if d == ".text" then inText := true
    return none
  let mut out : Array String := #[]
  let mut data : Array DataItem := #[]
  -- In the text section (not after a `.section`).
  let mut inText := true
  let mut seenEntry := false
  -- After the `.size` of the entry.
  let mut inTrailer := false
  -- After the routine: constants after the entry label (no instruction may follow).
  let mut ended := false
  let mut named : Array (String × String × Nat) := #[]
  let mut objects : Array (String × String × Nat) := #[]
  for h : i in [0:lines.length] do
    let line := lines[i]
    let n := i + 1
    let (code, sep) := codeOf line
    let at_ := s!"`{code}` at {file}:{n}"
    if code.isEmpty then
      out := out.push line
      continue
    -- A separator could hide a second statement behind a dropped directive.
    if sep then
      throw s!"include_asm: {at_}: statement separators (`;`) are not supported"
    let drop := out.push "#"
    let trailerOnly := s!"include_asm: {at_}: nothing may follow the `.size` directive in the \
      text section"
    if let some l := labelOf? code then
      let rest := ((code.splitOn ":").drop 1 |> ":".intercalate).trimAscii.toString
      if rest.startsWith "." then
        throw s!"include_asm: {at_}: a directive on the same line as a label is not supported"
      if !inText then
        data := data.push (.inl l)
        out := drop; continue
      if inTrailer then throw trailerOnly
      if ended then
        data := data.push (.inl l)
        out := drop; continue
      if some l == entry? then seenEntry := true
      out := out.push line
      continue
    unless code.startsWith "." do
      unless inText do
        throw s!"include_asm: {at_}: instructions are only allowed in the text section"
      if inTrailer then throw trailerOnly
      if ended then throw s!"include_asm: {at_}: an instruction may not follow the constants"
      out := out.push line
      continue
    let (d, args) := splitWord code
    -- The stack note, with the section name quoted or not.
    let stackNote := d == ".section" && (sectionOf args).1 == ".note.GNU-stack"
    if let some bytes := dataBytes? d args then
      let bytes ← match bytes with
        | .ok b => pure b
        | .error e => throw s!"include_asm: {at_}: {e}"
      if inText then
        unless seenEntry do
          throw s!"include_asm: {at_}: constants before the entry label must be in a \
            `.section .rodata` section"
        if inTrailer then throw trailerOnly
        ended := true
      data := pushBytes data bytes
      out := drop; continue
    if d == ".section" && !stackNote then
      let (name, flags) := sectionOf args
      unless isRodata name flags do
        throw s!"include_asm: {at_}: the only sections supported are read-only data \
          (`.rodata` or `.rodata.*`) and `.note.GNU-stack`"
      inText := false
      if seenEntry then ended := true
      out := drop; continue
    -- Alignment in a data section: fill bytes up to the next multiple of the alignment, counted
    -- from the start of the constants.
    if alignment.contains d && !inText then
      let (a, fill) ← match alignOf d args with
        | .ok r => pure r
        | .error e => throw s!"include_asm: {at_}: {e}"
      let len := dataLength data
      let pad := (a - len % a) % a
      if pad != 0 then data := pushBytes data (List.replicate pad fill)
      out := drop; continue
    -- `.type L,@object` and `.size L, …` for a label `L` of the constants (checked at the end).
    let ops := (args.splitOn ",").map (·.trimAscii.toString)
    let sym := ops.headD ""
    if (d == ".type" && ops == [sym, "@object"]) ||
        (d == ".size" && ops.length == 2 && some sym != entry?) then
      objects := objects.push (sym, code, n)
      out := drop; continue
    if seenEntry && (inTrailer || ended) &&
        (d == ".ident" || stackNote || (d == ".addrsig" && args.isEmpty)) then
      out := drop; continue
    -- Back to the text section, after constants before the entry label.
    if d == ".text" && args.isEmpty && !inText && !seenEntry then
      inText := true
      out := drop; continue
    unless inText do
      throw s!"include_asm: {at_}: the directive `{d}` is not supported in a data section"
    if inTrailer then
      -- Compilers close the frame description after `.size`.
      if d == ".cfi_endproc" && args.isEmpty then
        out := drop; continue
      throw s!"include_asm: {at_}: only `.cfi_endproc`, `.ident`, `.section .note.GNU-stack`, \
        `.addrsig` and read-only data may follow the `.size` directive"
    if d.startsWith ".cfi_" then
      unless seenEntry do
        throw s!"include_asm: {at_}: call-frame directives are only allowed inside the routine"
      out := drop; continue
    if alignment.contains d then
      if seenEntry then
        throw s!"include_asm: {at_}: alignment directives are only allowed before the entry \
          label or in a data section"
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
      if d == ".type" && ops != [sym, "@function"] then
        throw s!"include_asm: {at_}: only `.type S,@function` and `.type S,@object` are supported"
      if d != ".type" && ops.length != 1 then
        throw s!"include_asm: {at_}: `{d}` must name exactly one symbol, the entry label"
      named := named.push (sym, code, n)
      out := drop; continue
    if d == ".size" then
      unless seenEntry do throw s!"include_asm: {at_}: `.size` must follow the routine"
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
  for (sym, code, n) in objects do
    unless data.contains (.inl sym) do
      throw s!"include_asm: `{code}` at {file}:{n}: `{sym}` is not a label of the constants"
  return ("\n".intercalate out.toList, data)

/-- `include_asm "file.s"` is the Kraken x64 program in `file.s` (a path relative to the current
Lean file), for use as the program of an `Implements` spec, as in
`def prog : Program := include_asm "double.s"`. It reads compiler output in AT&T syntax: it drops the
directives that do not change the code (`.globl`, `.type`, `.cfi_*`, alignment before the entry
label, the `.size` trailer), places the literal data of a read-only constant pool after the code,
and reports an error for any other directive. The file's digest is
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
  let (text, data) ← match filterDirectives path.getString content with
    | .ok t => pure t
    | .error e => throwErrorAt path e
  let input : Manifest.Input :=
    { module := (← getEnv).mainModule, path := path.getString,
      sha256 := Sha256.hexDigest bytes }
  let code ← withRef path <| Kraken.X64.Parser.elabX64 text
  let some (_, ds) := code.listLit?
    | throwErrorAt path "include_asm: Kraken's parser did not produce a list literal"
  let dir (c : Name) (a : Expr) :=
    mkApp3 (mkConst c) (mkConst ``_root_.Instr) (mkConst ``_root_.ConstExpr) a
  let consts := data.toList.map fun
    | .inl l => dir ``Kraken.Directive.label (toExpr l)
    | .inr bs => dir ``Kraken.Directive.byteArray (toExpr (ByteArray.mk bs))
  let lit ← Meta.mkListLit (mkConst ``_root_.Directive) (ds ++ consts)
  return mkApp2 (mkConst ``includedAsm) (mkStrLit input.toJson.compress) lit

end AsmExtern
