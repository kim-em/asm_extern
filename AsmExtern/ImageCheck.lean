/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.CpuFlags
public import AsmExtern.ImageCheck.Elf
public import Init.Data.String.Basic

/-!
# The linked-image check

`check` decides whether a linked ELF image (an executable or a shared library) carries exactly the
checked routines. Its inputs are the image's bytes, the linker's map and diagnostic output of the
link that produced it (`lake run asm_extern_imagecheck` performs that link), the routines
of every module linked into it (from the certificate reader, run on all of those modules), the
facet aggregates that were linked (each with its member record and, per routine, the checked
bytes from the object check's evidence), and the caller objects with their C files.

**Which routines.** They are taken from the link map, not from the symbol table: every retained
input section named `.text.asm_extern_*`, with the input file it came from. Each must be the
`.text.S` of a linked facet aggregate whose member record lists `S`, for the module that owns `S`
according to the reader. A routine whose section the linker discarded (`--gc-sections`) has no
bytes in the image, and must then be neither defined nor referenced.

**For each retained routine `S`:**
- *symbol*: `.symtab` has exactly one definition of `S`, `STT_FUNC`, with the checked size, at the
  address where the map placed the section, which is a multiple of 16 (so the constants, which the
  object check places at a multiple of their alignment from the start of the section, are aligned
  in the image), and bound locally (`STB_LOCAL`, or `STB_GLOBAL` with
  `STV_HIDDEN` in an `ET_EXEC`); `.dynsym` has no entry for `S`;
- *bytes*: `[S, S + size)` lies in the file-backed part of exactly one `PT_LOAD` segment, which is
  executable and not writable, no other `PT_LOAD` segment's memory range overlaps it, and the bytes
  there are the checked bytes;
- *loader writes*: every dynamic relocation (`DT_RELA` and `DT_JMPREL`, read through
  `PT_DYNAMIC`) has a supported type with a fixed 8-byte write, and its write span does not
  overlap `[S, S + size)`. `DT_REL`, `DT_RELR` and `DT_TEXTREL` are rejected, and so is every
  other relocation type (`R_X86_64_COPY`, `R_X86_64_IRELATIVE`, …);
- *binding*: no dynamic relocation names `S`.

**For a retained routine `S` with a fallback symbol `F`** (from its evidence, which must agree
with the reader's record): the bytes are compared except for the 4 bytes of the displacement at
the offset the evidence records, and the jump's target, the end of the displacement plus its
value, sign-extended, must be the address of `F`'s single definition in `.symtab` (`STT_FUNC`),
outside `S`; no dynamic relocation names `F`. A jump through a PLT stub has another target. The
definition is the C object's of `S`'s module: the linker's symbol trace (`-y F`) shows exactly one
definition, by that object, and references only from it and from the module's aggregate (so no
`--defsym` or linker-script assignment); the map places that object's `.text.F` (Lean's C is
compiled with `-ffunction-sections`) once, at `F`'s address, and places no `.text.F` from any
other input; no other input defines `F` in its symbol tables (`checkInputs`, in
`asm_extern_imagecheck`); and only that module's C file may name `F`. That C file declares `F`
exactly once, as `LEAN_EXPORT` with the C prototype that the reader derived from the final
signature of the generated wrapper `X._asm_fallback` (the reader's record `wrapper`): the reader
has checked that this wrapper is the only declaration of the module exported as `F` (among its
constants and the export attribute's entries), that its value is the prototype, which has no
compiler override, that its signature is the extern's, and that its compiled code calls no
routine, so the definition of `F` in that object is the compiled wrapper.

**For a retained routine `S` with a gate on the flag `G`** (`Profile.gateFlag` of its capability
set, from its evidence, which must agree with the record): the 4 bytes of the gate's displacement
are not compared, and its target, the end of the displacement plus one (the `imm8` follows it)
plus its value, sign-extended, must be the address of `G`.

**The flag object** (`AsmExtern.CpuFlags`), if the image links it (the request's `flags`, whose
bytes `asm_extern_imagecheck` requires to be `CpuFlags.object`): each of the three flags has one
definition in `.symtab`, an `STT_OBJECT` of size 1, bound locally and absent from `.dynsym`, in a
`SHT_NOBITS` section that is writable and not executable, in one writable and not executable
`PT_LOAD` beyond its file-backed part, and in no loader write; the initializer
`asm_extern__cpu_init` has one definition, a local `STT_FUNC` of `CpuFlags.initSize` bytes in the
file-backed part of an executable, not writable `PT_LOAD`; its bytes are `CpuFlags.initBytes`
except its three store displacements, each of which resolves to its flag; no loader write
overlaps it; `DT_INIT_ARRAY` has a slot that holds its address (a `R_X86_64_RELATIVE` addend, or
the file's word); and the map places the flag object's `.text.asm_extern__cpu_init` once, at that
address. The `.init_array` check is for liveness only: if the initializer does not run, the flags
stay 0 and every gated call takes the fallback, so nothing relies on it for soundness. No other
symbol of `.symtab` or `.dynsym` is at a flag's byte or overlaps one (an alias, which the symbol
trace does not show). The symbol trace shows one definition of each flag, by the flag object, and references
only from it and from aggregates with a member gated on that flag. A gated routine in an image
without the flag object is rejected.

**For the image as a whole:** every `asm_extern_*` symbol of `.symtab` and `.dynsym` is a retained
checked routine, the fallback symbol of a routine of the image (each routine's own), or, with
the flag object, a flag or its initializer, and none is undefined (a reference from another component); the linker's symbol trace shows exactly one definition of each routine, from its aggregate, and references only
from the checked caller objects; every caller C file declares each `asm_extern_*` symbol it uses
exactly once, with the prototype the reader derived from the routine's final signature; and the
image is not IBT-marked. Whether it is SHSTK-marked is reported.
-/

public section

namespace AsmExtern.ImageCheck

open Elf

/-- A routine of a module linked into the image, as the reader reports it. -/
structure Routine where
  symbol : String
  module : String
  decl : String
  certificate : String
  typeHash : String
  cPrototype : String
  /-- The fallback symbol of the routine's expected-object record, if it has one. -/
  fallback : Option String := none
  /-- For a routine with a fallback symbol, the generated wrapper that the reader found exported
  as it, and the wrapper's C prototype, from the reader's record. -/
  wrapper : Option (String × String) := none
  /-- For a gated routine (an in-place routine with a nonempty capability set in its
  expected-object record), the flag of its gate (`Profile.gateFlag`). -/
  gate : Option String := none

/-- A routine of an aggregate, from its member record and its evidence. -/
structure Member where
  symbol : String
  member : String
  bytes : ByteArray
  /-- The fallback symbol, and the offset in the routine of the 4-byte displacement that the
  object's one relocation applies to (from the evidence). -/
  fallback : Option (String × Nat) := none
  /-- For a gated routine, the gate's flag and the offset of the displacement of the gate's
  `cmpb $0, flag(%rip)` (from the evidence). -/
  gate : Option (String × Nat) := none

/-- A facet aggregate that was linked. -/
structure Aggregate where
  module : String
  path : String
  members : Array Member
  /-- The digest of the reader's records of `module` that the facet checked the aggregate's
  objects against (its binding). -/
  recordsSha256 : String

/-- A caller object, checked against its recompilation, and the text of its C file. -/
structure Caller where
  module : String
  object : String
  cFile : String
  cText : String

structure Input where
  /-- The name of the image, for messages. -/
  name : String
  image : ByteArray
  /-- The text of the linker's map (`-Map`), if the image was linked by the checked link. -/
  map? : Option String
  /-- The linker's output: `--print-gc-sections` and the symbol trace (`-y S` for each routine and
  fallback symbol). -/
  linkerOutput : String := ""
  routines : Array Routine
  /-- The flag object, if it is linked: its path (the caller of `check` has compared its bytes
  with `AsmExtern.CpuFlags.object`). -/
  flags : Option String := none
  /-- The digest of the reader's records of each module, from the reader run on the image. -/
  recordDigests : Array (String × String) := #[]
  aggregates : Array Aggregate
  callers : Array Caller

/-- A retained routine, as placed in the image. -/
structure Placed where
  routine : Routine
  address : Nat
  size : Nat
  aggregate : String
  member : String

structure Report where
  /-- `ET_EXEC` or `ET_DYN`. -/
  kind : String
  shstk : Bool
  retained : Array Placed
  discarded : Array Routine

def fail {α} (msg : String) : Except String α := throw s!"imagecheck: {msg}"

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- The reserved prefix of the routines' symbols. -/
def symPrefix : String := "asm_extern_"

/-- The supported dynamic relocation types, each with an 8-byte write: `R_X86_64_64` (1),
`GLOB_DAT` (6), `JUMP_SLOT` (7), `RELATIVE` (8), `DTPMOD64` (16), `DTPOFF64` (17),
`TPOFF64` (18). -/
def supportedRelocs : List Nat := [1, 6, 7, 8, 16, 17, 18]

def relocName : Nat → String
  | 0 => "R_X86_64_NONE" | 1 => "R_X86_64_64" | 2 => "R_X86_64_PC32" | 5 => "R_X86_64_COPY"
  | 6 => "R_X86_64_GLOB_DAT" | 7 => "R_X86_64_JUMP_SLOT" | 8 => "R_X86_64_RELATIVE"
  | 10 => "R_X86_64_32" | 11 => "R_X86_64_32S" | 16 => "R_X86_64_DTPMOD64"
  | 17 => "R_X86_64_DTPOFF64" | 18 => "R_X86_64_TPOFF64" | 37 => "R_X86_64_IRELATIVE"
  | 38 => "R_X86_64_RELATIVE64" | n => s!"{n}"

/-- `a - b` as signed text, for messages about spans relative to a routine (`S − 4`). -/
def rel (a b : Nat) : String :=
  if a == b then "S" else if a > b then s!"S + {a - b}" else s!"S − {b - a}"

/-- An input section of the map: the file, the section name, its address and size. -/
structure MapSection where
  file : String
  sec : String
  address : Nat
  size : Nat

def parseHex (s : String) : Option Nat :=
  s.foldl (init := some 0) fun acc c => do
    let v ← acc
    let d ← if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
    return 16 * v + d

/-- The `file:(section)` form of LLD's map and of its `--print-gc-sections` output. -/
def splitInput (s : String) : Option (String × String) :=
  match s.splitOn ":(" with
  | [] | [_] => none
  | parts =>
    let sec := parts.getLast!
    if sec.endsWith ")" then
      some (":(".intercalate parts.dropLast, (sec.dropEnd 1).toString)
    else none

/-- The input sections named `.text.asm_extern_*` in an LLD map (`VMA LMA Size Align`, then the
output section, the input section `file:(section)` or a symbol, by indentation). -/
def mapRoutineSections (map : String) : Array MapSection := Id.run do
  let mut out := #[]
  let needle := s!":(.text.{symPrefix}"
  for line in map.splitOn "\n" do
    unless (line.splitOn needle).length > 1 do continue
    let toks := (line.splitOn " ").filter (· ≠ "")
    match toks with
    | vma :: _lma :: size :: _align :: rest@(_ :: _) =>
      let desc := " ".intercalate rest
      if let some (file, sec) := splitInput desc then
        if sec.startsWith s!".text.{symPrefix}" then
          if let (some a, some n) := (parseHex vma, parseHex size) then
            out := out.push { file, sec, address := a, size := n }
    | _ => pure ()
  return out

/-- The sections `--print-gc-sections` reports as removed. -/
def gcRoutineSections (out : String) : Array (String × String) := Id.run do
  let mut r := #[]
  let needle := s!":(.text.{symPrefix}"
  for line in out.splitOn "\n" do
    unless (line.splitOn needle).length > 1 do continue
    if let some rest := line.dropPrefix? "removing unused section " then
      if let some (file, sec) := splitInput rest.toString.trimAscii.toString then
        if sec.startsWith s!".text.{symPrefix}" then r := r.push (file, sec)
  return r

/-- The symbol trace of the link (`-y S`): `(file, kind, symbol)`, where `kind` is `reference`,
or the kind of definition (`definition`, `lazy definition`, `shared definition`,
`common definition`). -/
def traceLines (out : String) : Array (String × String × String) := Id.run do
  let mut r := #[]
  for line in out.splitOn "\n" do
    unless (line.splitOn s!" {symPrefix}").length > 1 do continue
    for (marker, kind) in [(": reference to ", "reference"), (": definition of ", "definition"),
        (": lazy definition of ", "lazy definition"),
        (": shared definition of ", "shared definition"),
        (": common definition of ", "common definition")] do
      match line.splitOn marker with
      | [file, sym] =>
        if sym.startsWith symPrefix then r := r.push (file, kind, sym.trimAscii.toString)
      | _ => pure ()
  return r

def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The identifiers with the prefix `asm_extern_` that occur in a C file outside string and
character literals and comments (Lean's C backend writes the names of declarations, such as
`asm_extern_freeze`, into string literals). -/
def cSymbols (text : String) : Array String := Id.run do
  let cs := text.toList.toArray
  let mut out := #[]
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '"' || c == '\'' then
      -- A literal, with backslash escapes.
      i := i + 1
      while i < cs.size && cs[i]! != c do
        i := i + (if cs[i]! == '\\' then 2 else 1)
      i := i + 1
    else if c == '/' && cs[i + 1]? == some '*' then
      i := i + 2
      while i + 1 < cs.size && !(cs[i]! == '*' && cs[i + 1]! == '/') do i := i + 1
      i := i + 2
    else if c == '/' && cs[i + 1]? == some '/' then
      while i < cs.size && cs[i]! != '\n' do i := i + 1
    else if isIdentChar c then
      let start := i
      while i < cs.size && isIdentChar cs[i]! do i := i + 1
      let ident := String.ofList (cs.extract start i).toList
      if ident.startsWith symPrefix && !out.contains ident then out := out.push ident
    else
      i := i + 1
  return out

/-- Whether `line` declares the C function `sym` (a top-level `T S(…);` line). -/
def declaresSym (sym line : String) : Bool :=
  match line.splitOn s!" {sym}(" with
  | [ty, rest] =>
    let ty := ty.trimAscii.toString
    !ty.isEmpty && ty.all (fun c => c.isAlphanum || c == '_' || c == ' ' || c == '*') &&
      rest.trimAscii.toString.endsWith ");"
  | _ => false

def check (inp : Input) : Except String Report := do
  let b := inp.image
  let name := inp.name
  let h ← (header b).mapError (s!"imagecheck: `{name}`: " ++ ·)
  let ps ← (phdrs b h).mapError (s!"imagecheck: `{name}`: " ++ ·)
  let secs ← (shdrs b h).mapError (s!"imagecheck: `{name}`: " ++ ·)
  let e {α} (x : Except String α) : Except String α := x.mapError (s!"imagecheck: `{name}`: " ++ ·)
  let some symtab := secs.find? (·.type == SHT_SYMTAB)
    | fail s!"`{name}` has no symbol table and cannot be image-checked"
  let dynsym? := secs.find? (·.type == SHT_DYNSYM)
  -- CET.
  let feats ← e (x86Features b ps)
  let ibt := feats.any (· &&& 1 != 0)
  let shstk := !feats.isEmpty && feats.all (· &&& 2 != 0)
  if ibt then
    fail s!"IBT-marked image `{name}`: asm_extern routines have no `endbr64`; indirect entry \
      under IBT is not supported"
  -- The dynamic section and its relocation tables (loader writes).
  let dyn ← e (dynamic b ps)
  let tag (t : Nat) := (dyn.find? (·.1 == t)).map (·.2)
  if (tag 17).isSome || (tag 18).isSome then fail "DT_REL relocations are not supported"
  if (tag 36).isSome || (tag 35).isSome then fail "DT_RELR relocations are not supported"
  if (tag 22).isSome || ((tag 30).getD 0) &&& 4 != 0 then fail "DT_TEXTREL is not supported"
  if let some pltrel := tag 20 then
    unless pltrel == 7 do fail "DT_PLTREL is not DT_RELA"
  if let some ent := tag 9 then
    unless ent == 24 do fail "DT_RELAENT is not 24"
  let rela ← e (relaTable b ps ((tag 7).getD 0) ((tag 8).getD 0) "DT_RELA")
  let jmprel ← e (relaTable b ps ((tag 23).getD 0) ((tag 2).getD 0) "DT_JMPREL")
  let relocs := rela ++ jmprel
  for r in relocs do
    unless supportedRelocs.contains r.type do
      fail s!"relocation type {relocName r.type} is not supported (in {r.table}, at {hex r.offset})"
  -- Symbols with the reserved prefix.
  let syms ← e (symbolsWithPrefix b secs symtab symPrefix)
  let dsyms ← match dynsym? with
    | some d => e (symbolsWithPrefix b secs d symPrefix)
    | none => pure #[]
  -- A dynamic relocation that names a reserved symbol binds a call across components.
  if let some d := dynsym? then
    for r in relocs do
      if r.sym != 0 then
        let n ← e (symbolName b secs d r.sym)
        if inp.routines.any (·.fallback == some n) then
          fail s!"`{name}` binds the fallback symbol `{n}` at load time (a {relocName r.type} \
            relocation): the jump to it must resolve to its definition in the image at link time \
            (link the routine into an executable, or into a shared library in which `{n}` is not \
            preemptible)"
        if n.startsWith symPrefix then
          fail s!"`{name}` references `{n}` from another component (a {relocName r.type} \
            relocation); calls across shared libraries are not covered (link the defining \
            library's objects into this component)"
  for s in syms ++ dsyms do
    if s.shndx == SHN_UNDEF then
      fail s!"`{name}` references `{s.name}` from another component; calls across shared \
        libraries are not covered (link the defining library's objects into this component)"
  -- Each fallback symbol is one routine's, and no routine's symbol.
  for r in inp.routines do
    if let some fb := r.fallback then
      unless (inp.routines.filter (·.fallback == some fb)).size == 1 &&
          !inp.routines.any (·.symbol == fb) do
        fail s!"the fallback symbol `{fb}` of `{r.symbol}` is another routine's symbol or fallback \
          symbol"
  -- The routines of the image, from the link map.
  let placed := match inp.map? with
    | some m => mapRoutineSections m
    | none => #[]
  let removed := gcRoutineSections inp.linkerOutput
  let mut retained : Array Placed := #[]
  -- The sections `.text.F` of fallback symbols `F` (Lean's C is compiled with
  -- `-ffunction-sections`), each from the C object of the module of `F`'s routine.
  let mut fallbackPlaced : Array (String × Nat) := #[]
  -- The initializer's section, from the flag object, placed once.
  let mut initPlaced : Array Nat := #[]
  for ms in placed do
    let sym := (ms.sec.drop ".text.".length).toString
    if sym == CpuFlags.init then
      unless inp.flags == some ms.file do
        fail s!"the section `{ms.sec}` comes from `{ms.file}`, which is not the flag object"
      initPlaced := initPlaced.push ms.address
      continue
    if let some r := inp.routines.find? (·.fallback == some sym) then
      unless inp.callers.any fun c => c.object == ms.file && c.module == r.module do
        fail s!"the section `{ms.sec}` comes from `{ms.file}`, which is not the C object of \
          `{r.module}`"
      fallbackPlaced := fallbackPlaced.push (sym, ms.address)
      continue
    let some agg := inp.aggregates.find? (·.path == ms.file)
      | fail s!"the section `{ms.sec}` comes from `{ms.file}`, which is not a checked aggregate"
    let some mem := agg.members.find? (·.symbol == sym)
      | fail s!"the section `{ms.sec}` of `{ms.file}` is not in its member record"
    let some r := inp.routines.find? (·.symbol == sym)
      | fail s!"`{sym}` is not a routine of any module linked into `{name}`"
    unless r.module == agg.module do
      fail s!"`{sym}` belongs to `{r.module}`, but comes from the aggregate of `{agg.module}`"
    if retained.any (·.routine.symbol == sym) then
      fail s!"the section `{ms.sec}` is placed more than once"
    unless ms.size == mem.bytes.size do
      fail s!"the map gives `{ms.sec}` {ms.size} bytes, but the checked routine has \
        {mem.bytes.size}"
    retained := retained.push { routine := r, address := ms.address, size := mem.bytes.size,
                                aggregate := agg.path, member := mem.member }
  let mut discarded : Array Routine := #[]
  for agg in inp.aggregates do
    for mem in agg.members do
      let isRetained := retained.any (·.routine.symbol == mem.symbol)
      let isRemoved := removed.any (· == (agg.path, s!".text.{mem.symbol}"))
      if isRetained && isRemoved then
        fail s!"the map places `.text.{mem.symbol}`, which the linker reports as removed"
      unless isRetained || isRemoved do
        fail s!"the link map neither places nor removes `.text.{mem.symbol}` of `{agg.path}`"
      if isRemoved then
        let some r := inp.routines.find? (·.symbol == mem.symbol)
          | fail s!"`{mem.symbol}` is not a routine of any module linked into `{name}`"
        discarded := discarded.push r
  -- Every routine of every module linked into the image is accounted for: retained (placed by
  -- the map) or discarded (reported removed from its aggregate by the linker), never absent.
  for r in inp.routines do
    unless retained.any (·.routine.symbol == r.symbol) || discarded.any (·.symbol == r.symbol) do
      if inp.aggregates.any (·.module == r.module) then
        fail s!"`{r.symbol}` of `{r.module}` is neither placed in `{name}` nor removed by the linker"
      else
        fail s!"`{r.symbol}` is a routine of `{r.module}`, which is linked into `{name}`, but the \
          `asm_extern.o` aggregate of `{r.module}` is not (its library's native facets must \
          include it)"
  -- Each aggregate was checked against the reader's records that the image's reader run gives.
  for agg in inp.aggregates do
    let some (_, d) := inp.recordDigests.find? (·.1 == agg.module)
      | fail s!"the reader run on `{name}` has no records of `{agg.module}`, whose aggregate is \
          linked"
    unless d == agg.recordsSha256 do
      fail s!"the aggregate `{agg.path}` was checked against other records of `{agg.module}` \
        (digest {agg.recordsSha256}) than the reader gives for the modules of `{name}` \
        (digest {d}): it is not the current build's"
  -- The members of each aggregate are exactly its module's routines.
  for agg in inp.aggregates do
    let mine := (inp.routines.filter (·.module == agg.module)).map (·.symbol)
    let ms := agg.members.map (·.symbol)
    unless mine.all ms.contains && ms.all mine.contains do
      fail s!"the aggregate `{agg.path}` holds {ms.toList}, but the routines of `{agg.module}` \
        are {mine.toList}"
    for mem in agg.members do
      let some r := inp.routines.find? (·.symbol == mem.symbol) | fail "internal error"
      unless mem.fallback.map (·.1) == r.fallback do
        fail s!"the evidence of `{mem.symbol}` in `{agg.path}` has the fallback symbol \
          {mem.fallback.map (·.1)}, but its expected-object record has {r.fallback}"
      unless mem.gate.map (·.1) == r.gate do
        fail s!"the evidence of `{mem.symbol}` in `{agg.path}` has the gate {mem.gate.map (·.1)}, \
          but its expected-object record gives {r.gate}"
  -- The flags of the flag object (`AsmExtern.CpuFlags`): each defined once, in zero-initialised
  -- memory that is writable and not executable and that the loader does not write. Its
  -- initializer is checked after the routines.
  let loads := ps.filter (·.type == PT_LOAD)
  let mut flagAddrs : Array (String × Nat) := #[]
  if inp.flags.isSome then
    for f in CpuFlags.flags do
      let defs := syms.filter fun s => s.name == f && s.shndx != SHN_UNDEF
      let #[d] := defs
        | fail s!"`.symtab` of `{name}` has {defs.size} definitions of the flag `{f}`, not one"
      unless d.type == 1 && d.size == 1 do
        fail s!"the flag `{f}` is not an STT_OBJECT of size 1 in `{name}`"
      unless d.bind == 0 || (d.bind == 1 && d.vis == 2 && h.type == 2) do
        fail s!"the flag `{f}` is not bound locally in `{name}`"
      if dsyms.any (·.name == f) then fail s!"`.dynsym` of `{name}` has an entry for `{f}`"
      let some sec := secs[d.shndx]?
        | fail s!"the flag `{f}` is in section {d.shndx}, which `{name}` does not have"
      -- `SHT_NOBITS` (8), `SHF_WRITE | SHF_ALLOC` (3), not `SHF_EXECINSTR` (4).
      unless sec.type == 8 && sec.flags &&& 3 == 3 && sec.flags &&& 4 == 0 do
        fail s!"the flag `{f}` is in `{sec.name}`, which is not a writable, non-executable \
          SHT_NOBITS section"
      let segs := loads.filter fun q => q.vaddr ≤ d.value && d.value < q.vaddr + q.memsz
      let #[seg] := segs | fail s!"the flag `{f}` is not in exactly one PT_LOAD segment"
      unless seg.flags &&& PF_W != 0 && seg.flags &&& PF_X == 0 do
        fail s!"the flag `{f}` is in a segment that is not writable, or is executable"
      unless seg.vaddr + seg.filesz ≤ d.value do
        fail s!"the flag `{f}` is in the file-backed part of its segment, so it is not \
          zero-initialised"
      for r in relocs do
        if r.offset ≤ d.value && d.value < r.offset + 8 then
          fail s!"the loader writes the flag `{f}` ({relocName r.type} at {hex r.offset}, in \
            {r.table})"
      flagAddrs := flagAddrs.push (f, d.value)
    -- No other symbol names a flag byte: a symbol at one of them, or whose bytes overlap one, is
    -- an alias that the linker's symbol trace (`-y`) does not show
    -- (`--defsym=a=asm_extern__cpu_bmi2` defines `a` with size 0 at the flag's address). Section
    -- and file symbols are not names. Every symbol, not only those with the reserved prefix.
    let every ← e (symbolsWithPrefix b secs symtab "")
    let dEvery ← match dynsym? with
      | some d => e (symbolsWithPrefix b secs d "")
      | none => pure #[]
    for x in every ++ dEvery do
      if x.shndx == SHN_UNDEF || x.type == 3 || x.type == 4 then continue
      if flagAddrs.contains (x.name, x.value) && x.size == 1 then continue
      for (f, fa) in flagAddrs do
        if (x.value ≤ fa && fa < x.value + x.size) || x.value == fa then
          fail s!"`{name}` has the symbol `{x.name}` at {hex x.value} (size {x.size}), which \
            names the byte of the flag `{f}`"
  -- Each retained routine.
  for p in retained do
    let sym := p.routine.symbol
    let some agg := inp.aggregates.find? (·.path == p.aggregate) | fail "internal error"
    let some mem := agg.members.find? (·.symbol == sym) | fail "internal error"
    -- Symbol.
    let defs := syms.filter fun s => s.name == sym && s.shndx != SHN_UNDEF
    let #[s] := defs | fail s!"`.symtab` of `{name}` has {defs.size} definitions of `{sym}`, not one"
    unless s.type == 2 do fail s!"`{sym}` is not STT_FUNC in `{name}`"
    unless s.size == p.size do
      fail s!"the size of `{sym}` in `{name}` is {s.size}, but the checked routine has {p.size} bytes"
    unless s.value == p.address do
      fail s!"`{sym}` is at {hex s.value}, but the map placed its section at {hex p.address}"
    unless s.value % 16 == 0 do
      fail s!"`{sym}` is at {hex s.value}, which is not a multiple of 16, the alignment of its section"
    unless s.bind == 0 || (s.bind == 1 && s.vis == 2 && h.type == 2) do
      fail s!"`{sym}` is not bound locally in `{name}` (binding {s.bind}, visibility {s.vis})"
    if dsyms.any (·.name == sym) then fail s!"`.dynsym` of `{name}` has an entry for `{sym}`"
    -- Bytes.
    let lo := p.address
    let hi := p.address + p.size
    let loads := ps.filter (·.type == PT_LOAD)
    let covering := loads.filter fun q => q.vaddr ≤ lo && hi ≤ q.vaddr + q.filesz
    let overlapping := loads.filter fun q => q.vaddr < hi && lo < q.vaddr + q.memsz
    let #[seg] := covering
      | fail s!"`{sym}` is not inside the file-backed part of exactly one PT_LOAD segment"
    unless overlapping.size == 1 do fail s!"`{sym}` is mapped by more than one segment"
    -- Readable too: a routine reads its constants from its own bytes; required of every
    -- routine, since this check has no program.
    unless seg.flags &&& PF_X != 0 && seg.flags &&& PF_R != 0 && seg.flags &&& PF_W == 0 do
      fail s!"`{sym}` is in a segment that is not readable and executable, or is writable"
    let off := seg.offset + (lo - seg.vaddr)
    unless off + p.size ≤ b.size do fail s!"the bytes of `{sym}` are outside the file"
    -- With a fallback symbol, the 4 bytes of the relocated displacement are the linker's, and so
    -- are those of the gate's.
    let disps := (mem.fallback.map (·.2)).toList ++ (mem.gate.map (·.2)).toList
    for i in [0:p.size] do
      if disps.any fun o => o ≤ i && i < o + 4 then continue
      unless b.get! (off + i) == mem.bytes.get! i do
        fail s!"bytes of `{sym}` differ from the checked object at offset {i}"
    -- The fallback jump: its displacement resolves to the address of the fallback symbol's
    -- single definition, outside the routine. A jump through a PLT stub, or to anything else,
    -- resolves to another address.
    if let some (fb, o) := mem.fallback then
      unless o + 4 ≤ p.size do fail s!"the displacement of the jump to `{fb}` is outside `{sym}`"
      let v ← e (u32 b (off + o))
      let target := (lo + o + 4 + v + (if v ≥ 2 ^ 31 then 2 ^ 64 - 2 ^ 32 else 0)) % 2 ^ 64
      let fdefs := syms.filter fun s => s.name == fb && s.shndx != SHN_UNDEF
      let #[fd] := fdefs
        | fail s!"`.symtab` of `{name}` has {fdefs.size} definitions of the fallback symbol \
            `{fb}` of `{sym}`, not one"
      unless fd.type == 2 do fail s!"the fallback symbol `{fb}` is not STT_FUNC in `{name}`"
      unless target == fd.value do
        fail s!"the jump of `{sym}` to `{fb}` resolves to {hex target}, not to the definition \
          of `{fb}` at {hex fd.value} (a jump through the PLT resolves to its stub)"
      if lo ≤ target && target < hi then
        fail s!"the jump of `{sym}` to `{fb}` resolves inside the routine"
    -- The gate: its displacement, which ends one byte before the gate's end (the immediate 0
    -- follows it), resolves to the flag of the routine's capability set.
    if let some (g, o) := mem.gate then
      unless o + 5 ≤ p.size do fail s!"the displacement of the gate of `{sym}` is outside it"
      let v ← e (u32 b (off + o))
      let target := (lo + o + 5 + v + (if v ≥ 2 ^ 31 then 2 ^ 64 - 2 ^ 32 else 0)) % 2 ^ 64
      let some (_, fa) := flagAddrs.find? (·.1 == g)
        | fail s!"the gate of `{sym}` reads `{g}`, but `{name}` does not link the flag object that \
            defines it"
      unless target == fa do
        fail s!"the gate of `{sym}` reads {hex target}, not the flag `{g}` at {hex fa}"
    -- Loader writes.
    for r in relocs do
      if r.offset < hi && lo < r.offset + 8 then
        fail s!"the loader writes [{rel r.offset lo}, {rel (r.offset + 8) lo}) with `S` = \
          `{sym}` ({relocName r.type} at {hex r.offset}, in {r.table}), which overlaps the routine"
  -- The flag object's initializer, defined once, its bytes those of the flag object with its
  -- stores resolved to the flags, and in `.init_array`. It comes after the routines, whose
  -- segment checks are then the ones that report a change to a segment they share with it.
  if inp.flags.isSome then
    let defs := syms.filter fun s => s.name == CpuFlags.init && s.shndx != SHN_UNDEF
    let #[d] := defs
      | fail s!"`.symtab` of `{name}` has {defs.size} definitions of `{CpuFlags.init}`, not one"
    unless d.type == 2 && d.size == CpuFlags.initSize && d.bind == 0 do
      fail s!"`{CpuFlags.init}` is not a local STT_FUNC of {CpuFlags.initSize} bytes in `{name}`"
    if dsyms.any (·.name == CpuFlags.init) then
      fail s!"`.dynsym` of `{name}` has an entry for `{CpuFlags.init}`"
    let lo := d.value
    let hi := lo + CpuFlags.initSize
    let covering := loads.filter fun q => q.vaddr ≤ lo && hi ≤ q.vaddr + q.filesz
    let overlapping := loads.filter fun q => q.vaddr < hi && lo < q.vaddr + q.memsz
    let #[seg] := covering
      | fail s!"`{CpuFlags.init}` is not inside the file-backed part of exactly one PT_LOAD segment"
    unless overlapping.size == 1 do fail s!"`{CpuFlags.init}` is mapped by more than one segment"
    unless seg.flags &&& PF_X != 0 && seg.flags &&& PF_W == 0 do
      fail s!"`{CpuFlags.init}` is in a segment that is not executable, or is writable"
    let off := seg.offset + (lo - seg.vaddr)
    unless off + CpuFlags.initSize ≤ b.size do fail s!"the bytes of `{CpuFlags.init}` are outside the file"
    for i in [0:CpuFlags.initSize] do
      if CpuFlags.initStores.any fun (o, _) => o ≤ i && i < o + 4 then continue
      unless b.get! (off + i) == CpuFlags.initBytes.get! i do
        fail s!"bytes of `{CpuFlags.init}` differ from the flag object at offset {i}"
    for (o, f) in CpuFlags.initStores do
      let v ← e (u32 b (off + o))
      let target := (lo + o + 4 + v + (if v ≥ 2 ^ 31 then 2 ^ 64 - 2 ^ 32 else 0)) % 2 ^ 64
      unless flagAddrs.contains (f, target) do
        fail s!"the store of `{CpuFlags.init}` at offset {o} resolves to {hex target}, not to the \
          flag `{f}`"
    for r in relocs do
      if r.offset < hi && lo < r.offset + 8 then
        fail s!"the loader writes `{CpuFlags.init}` ({relocName r.type} at {hex r.offset})"
    -- `DT_INIT_ARRAY` (25) and `DT_INIT_ARRAYSZ` (27): a slot holds the initializer's address,
    -- written by the linker (`ET_EXEC`) or by an `R_X86_64_RELATIVE` relocation. This is for
    -- liveness only: without the slot, or with a wrong one, the initializer does not run, the flags
    -- stay 0 and every gated call takes the fallback. Soundness does not rest on it.
    let (some ia, some iasz) := (tag 25, tag 27)
      | fail s!"`{name}` has no DT_INIT_ARRAY, so the flag object's initializer does not run"
    let mut found := false
    for i in [0:iasz / 8] do
      let a := ia + 8 * i
      match relocs.find? (·.offset == a) with
      | some r => if r.type == 8 && r.addend == lo then found := true
      | none =>
        if let some o := fileOffset ps a then
          if (← e (u64 b o)) == lo then found := true
    unless found do
      fail s!"`.init_array` of `{name}` does not hold `{CpuFlags.init}` at {hex lo}"
    unless initPlaced == #[lo] do
      fail s!"the link map does not place `.text.{CpuFlags.init}` of the flag object once, at \
        the address of `{CpuFlags.init}`"
  -- Every reserved symbol of the image is a retained routine, a fallback symbol, or a symbol of the
  -- flag object (checked above).
  let ofFlags (n : String) := inp.flags.isSome && (CpuFlags.flags.contains n || n == CpuFlags.init)
  for s in syms ++ dsyms do
    unless retained.any (·.routine.symbol == s.name) ||
        inp.routines.any (·.fallback == some s.name) || ofFlags s.name do
      fail s!"`{name}` has the symbol `{s.name}`, which is not a checked routine of the image"
  -- Provenance, from the linker's symbol trace.
  let trace := traceLines inp.linkerOutput
  for (file, kind, sym) in trace do
    let some r := inp.routines.find? (·.symbol == sym) | continue
    let some agg := inp.aggregates.find? (·.module == r.module)
      | fail s!"`{sym}` of `{r.module}` is referenced, but no aggregate of `{r.module}` is linked"
    if kind == "reference" then
      if file != agg.path then
        let some c := inp.callers.find? (·.object == file)
          | fail s!"`{file}` references `{sym}`, but it is not a checked caller object"
        -- The reference is one whose prototype the C file declares (checked below).
        unless (cSymbols c.cText).contains sym do
          fail s!"`{file}` references `{sym}`, but its C file `{c.cFile}` does not declare it"
    else
      unless kind == "definition" && file == agg.path do
        fail s!"`{sym}` comes from `{file}` ({kind}), not from the checked object `{agg.path}`"
  -- The flags: one definition, by the flag object, and references only from it and from the
  -- aggregates of routines gated on them.
  if let some fo := inp.flags then
    for f in CpuFlags.flags do
      let defs := trace.filter fun (_, k, s) => s == f && k != "reference"
      unless defs.map (fun (file, k, _) => (file, k)) == #[(fo, "definition")] do
        fail s!"the linker's symbol trace does not show exactly one definition of the flag `{f}`, \
          by the flag object {fo}"
      for (file, k, s) in trace do
        if s == f && k == "reference" && file != fo then
          unless inp.aggregates.any fun a => a.path == file &&
              a.members.any (·.gate.map (·.1) == some f) do
            fail s!"`{file}` references the flag `{f}`, but it is not the aggregate of a routine \
              gated on it"
  for p in retained do
    let sym := p.routine.symbol
    let n := trace.filter fun (_, k, s) => s == sym && k != "reference"
    unless n.size == 1 do
      fail s!"the linker's symbol trace has {n.size} definitions of `{sym}`, not one"
  -- Fallback symbols: the trace shows exactly one definition, by the C object of the routine's
  -- module, and references only from it and from the module's aggregate (so no `--defsym` or
  -- linker-script assignment); and the map places that object's section `.text.F` at the address
  -- of `F` in `.symtab`, so `F` is that object's code.
  for p in retained do
    let r := p.routine
    let some fb := r.fallback | continue
    let mine (file : String) := inp.callers.any fun c => c.object == file && c.module == r.module
    let defs := trace.filter fun (_, k, s) => s == fb && k != "reference"
    let #[(dfile, dkind, _)] := defs
      | fail s!"the linker's symbol trace has {defs.size} definitions of the fallback symbol \
          `{fb}`, not one"
    unless dkind == "definition" && mine dfile do
      fail s!"the fallback symbol `{fb}` comes from `{dfile}` ({dkind}), not from the C object \
        of `{r.module}`"
    for (file, k, s) in trace do
      if s == fb && k == "reference" && !(mine file || file == p.aggregate) then
        fail s!"`{file}` references the fallback symbol `{fb}`"
    let fdefs := syms.filter fun s => s.name == fb && s.shndx != SHN_UNDEF
    let places := fallbackPlaced.filter (·.1 == fb)
    unless places.size == 1 && fdefs.size == 1 && places.all (some ·.2 == (fdefs[0]?.map (·.value))) do
      fail s!"the link map does not place the section `.text.{fb}` of the C object of \
        `{r.module}` once, at the address of `{fb}` in `.symtab`"
  -- The prototypes in the callers' C files: every reference.
  for c in inp.callers do
    let lines := c.cText.splitOn "\n"
    for sym in cSymbols c.cText do
      -- The declaring module's C file defines the fallback symbols of its routines, each as the
      -- exported function of its generated wrapper.
      if let some r := inp.routines.find? (·.fallback == some sym) then
        unless r.module == c.module do
          fail s!"the C file `{c.cFile}` of `{c.module}` names `{sym}`, the fallback symbol of \
            `{r.symbol}` of `{r.module}`"
        let some (w, proto) := r.wrapper
          | fail s!"the reader's record of `{r.symbol}` has the fallback symbol `{sym}` but no \
              wrapper"
        match lines.filter (declaresSym sym) with
        | [line] =>
          unless line.trimAscii.toString == "LEAN_EXPORT " ++ proto do
            fail s!"the C file `{c.cFile}` of `{c.module}` declares `{line.trimAscii}`, but the \
              final signature of the fallback wrapper `{w}` gives `LEAN_EXPORT {proto}`"
        | [] => fail s!"the C file `{c.cFile}` of `{c.module}` does not declare the fallback \
            symbol `{sym}`"
        | _ => fail s!"the C file `{c.cFile}` of `{c.module}` declares `{sym}` more than once"
        continue
      let some r := inp.routines.find? (·.symbol == sym)
        | fail s!"the C file `{c.cFile}` of `{c.module}` uses `{sym}`, which is not a routine of \
            any module linked into `{name}`"
      match lines.filter (declaresSym sym) with
      | [line] =>
        unless line.trimAscii.toString == r.cPrototype do
          fail s!"the C file `{c.cFile}` of `{c.module}` declares `{line.trimAscii}`, but the \
            final signature of `{r.decl}` gives `{r.cPrototype}`"
      | [] => fail s!"the C file `{c.cFile}` of `{c.module}` uses `{sym}` without its prototype"
      | _ => fail s!"the C file `{c.cFile}` of `{c.module}` declares `{sym}` more than once"
  return { kind := if h.type == 2 then "ET_EXEC" else "ET_DYN", shstk, retained, discarded }

end AsmExtern.ImageCheck
