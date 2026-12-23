/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExtern.CpuFlags
import AsmExtern.ImageCheck
import AsmExtern.Manifest
import AsmExtern.Sha256
import Lean.Data.Json

/-!
# `asm_extern_imagecheck`: the linked-image check

```
asm_extern_imagecheck <request.json>
```

`lake run asm_extern_imagecheck` writes the request after it has performed the checked link;
the request can also be written by hand for an image linked elsewhere (the CET, binding
and constructed-ELF fixtures do this). It names:
- `name`, `image`: the image and the name used in messages;
- `map`, `linkerOutput` (optional): LLD's link map and the linker's standard output for the link
  (`--print-gc-sections` and the symbol trace `-y S` of every routine and fallback symbol);
- `scan` (optional): the output directory of the certificate reader `asm_extern_read`, run on every
  module linked into the image: its inventory and per-module records, each checked against the
  digest the inventory lists (as the `asm_extern.o` facet does);
- `libraryInventories`: the inventories of the libraries whose facet aggregates were linked; for
  each aggregate's module, its routines there must be the scan's;
- `aggregates`: the linked facet aggregates, with the SHA-256 that was linked. Beside each is its
  member record `members.json`, which must name it and have that digest, and for each routine the
  evidence of the object check, whose digest must be the member's;
- `callers`: the caller objects (already compared with their checked recompilation) and their C
  files;
- `flags` (optional): the flag object (`AsmExtern.CpuFlags`), if it is a link input; its bytes
  must be `AsmExtern.CpuFlags.object`;
- `link`: a description of the link, copied into the report;
- `report`: where to write the report.

It then runs `AsmExtern.ImageCheck.check` on the image's bytes, read once, and, only if it
passes, writes the report: the image's SHA-256 (of those bytes), its kind, its SHSTK marking, and
every routine of the image, retained (with its address, size, aggregate and member) or discarded.
-/

open Lean AsmExtern AsmExtern.ImageCheck

namespace AsmExtern.ImageCheckMain

def readJson (what : String) (f : System.FilePath) : ExceptT String IO Json := do
  let text ← try IO.FS.readFile f catch e => throw s!"imagecheck: cannot read {what} {f}: {e}"
  match Json.parse text with
  | .ok j => pure j
  | .error e => throw s!"imagecheck: {what} {f} is not JSON: {e}"

def lift {α} (what : String) (x : Except String α) : ExceptT String IO α :=
  match x with
  | .ok a => pure a
  | .error e => throw s!"imagecheck: {what}: {e}"

def unhex (s : String) : Option ByteArray := do
  let digit (c : Char) : Option Nat :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
  let cs := s.toList.toArray
  unless cs.size % 2 == 0 do none
  let mut out := ByteArray.empty
  for i in [0:cs.size / 2] do
    out := out.push (16 * (← digit cs[2 * i]!) + (← digit cs[2 * i + 1]!)).toUInt8
  return out

/-- SHA-256 of bytes already read, by `sha256sum` on its standard input (an image can be large). -/
def sha256Bytes (b : ByteArray) : IO String := do
  let child ← IO.Process.spawn { cmd := "sha256sum", stdin := .piped, stdout := .piped }
  let (stdin, child) ← child.takeStdin
  let out ← IO.asTask child.stdout.readToEnd
  stdin.write b
  stdin.flush
  let _ := stdin
  let code ← child.wait
  let out ← IO.ofExcept out.get
  unless code == 0 do throw <| .userError "sha256sum failed"
  return (out.splitOn " ").headD ""

def nameStr (j : Json) : Except String String := return (← Manifest.decName j).toString

/-- The routines of the scan: the inventory's, with the C prototype from each module's records,
whose digest must be the one the inventory lists. -/
def scanRoutines (dir : System.FilePath) :
    ExceptT String IO (Array Routine × Array (String × String)) := do
  let inv ← readJson "the reader's inventory" (dir / "inventory.json")
  let records ← lift "the reader's inventory" do
    unless (← inv.getObjValAs? String "schema") == "asm_extern.inventory" &&
      (← inv.getObjValAs? Nat "version") == 1 do throw "not an inventory, version 1"
    (← inv.getObjVal? "records").getArr?
  let mut out := #[]
  let mut digests := #[]
  for rec in records do
    let (mod, digest) ← lift "the reader's inventory" do
      return (← Manifest.decName (← rec.getObjVal? "module"), ← rec.getObjValAs? String "sha256")
    digests := digests.push (mod.toString, digest)
    let file := dir / "modules" / s!"{mod}.json"
    let bytes ← try IO.FS.readBinFile file catch e => throw s!"imagecheck: cannot read {file}: {e}"
    unless Sha256.hexDigest bytes == digest do
      throw s!"imagecheck: the reader's records of `{mod}` do not have the digest its inventory lists"
    let some text := String.fromUTF8? bytes | throw s!"imagecheck: {file} is not UTF-8"
    let rs ← lift s!"the reader's records of `{mod}`" do
      let j ← Json.parse text
      unless (← Manifest.decName (← j.getObjVal? "module")) == mod do throw "another module's"
      (← j.getObjVal? "routines").getArr?
    for r in rs do
      out := out.push (← lift s!"the reader's records of `{mod}`" do
        return { symbol := ← r.getObjValAs? String "symbol", module := mod.toString,
                 decl := ← nameStr (← r.getObjVal? "decl"),
                 certificate := ← nameStr (← r.getObjVal? "certificate"),
                 typeHash := ← r.getObjValAs? String "typeHash",
                 cPrototype := ← r.getObjValAs? String "cPrototype",
                 fallback := ← match (← r.getObjVal? "expected").getObjVal? "fallback" with
                   | .error _ => pure none
                   | .ok v => some <$> v.getStr?
                 gate := ← do
                   let caps ← match (← r.getObjVal? "expected").getObjVal? "capabilities" with
                     | .error _ => pure #[]
                     | .ok v => (← v.getArr?).mapM (·.getStr?)
                   match caps.toList with
                     | [] => pure none
                     | ["bmi2"] => pure (some CpuFlags.bmi2)
                     | ["adx"] => pure (some CpuFlags.adx)
                     | ["bmi2", "adx"] => pure (some CpuFlags.bmi2Adx)
                     | cs => throw s!"unknown capability set {cs}"
                 wrapper := ← match r.getObjVal? "wrapper" with
                   | .error _ => pure none
                   | .ok w => do
                     let d ← Manifest.decName (← r.getObjVal? "decl")
                     let wd ← Manifest.decName (← w.getObjVal? "decl")
                     unless wd == Manifest.wrapperFor d do
                       throw s!"the wrapper of `{d}` is `{wd}`, not `{Manifest.wrapperFor d}`"
                     pure (some (wd.toString, ← w.getObjValAs? String "cPrototype")) }
                 : Routine)
  -- Exactly the inventory's routines.
  let invRs ← lift "the reader's inventory" do
    (← (← inv.getObjVal? "routines").getArr?).mapM fun r => do
      return (← r.getObjValAs? String "symbol", (← Manifest.decName (← r.getObjVal? "module")).toString,
        ← r.getObjValAs? String "typeHash")
  unless invRs == out.map (fun r => (r.symbol, r.module, r.typeHash)) do
    throw "imagecheck: the reader's records are not its inventory's routines"
  return (out, digests)

/-- The routines a library inventory lists for `mod`: `(symbol, certificate, typeHash)`. -/
def inventoryRoutines (inv : Json) (mod : String) : Except String (Array (String × String × String)) := do
  let rs ← (← inv.getObjVal? "routines").getArr?
  let rs ← rs.filterM fun r => do return (← nameStr (← r.getObjVal? "module")) == mod
  rs.mapM fun r => do return (← r.getObjValAs? String "symbol",
    ← nameStr (← r.getObjVal? "certificate"), ← r.getObjValAs? String "typeHash")

/-- A linked aggregate, with its member record and evidence, and the library inventory (path and
digest) that its binding records. -/
def readAggregate (j : Json) : ExceptT String IO (Aggregate × String × String) := do
  let (mod, path, linked) ← lift "the request" do
    return (← nameStr (← j.getObjVal? "module"), ← j.getObjValAs? String "path",
      ← j.getObjValAs? String "sha256")
  let bytes ← try IO.FS.readBinFile path catch e =>
    throw s!"imagecheck: cannot read the aggregate {path}: {e}"
  let now ← sha256Bytes bytes
  unless now == linked do
    throw s!"imagecheck: the aggregate `{path}` has changed since it was linked"
  let dir := (System.FilePath.mk path).parent.getD "."
  -- The binding the facet wrote in the run that built this aggregate: the reader record and
  -- inventory it was checked against, and the digests of its member record and evidence.
  let binding ← readJson "the aggregate's binding" (dir / "binding.json")
  let (bRecords, bInvPath, bInvSha, bMembers, bEvidence) ← lift s!"the binding of `{path}`" do
    unless (← binding.getObjValAs? String "schema") == "asm_extern.aggregate-binding" &&
      (← binding.getObjValAs? Nat "version") == 1 do throw "not an aggregate binding, version 1"
    unless (← binding.getObjValAs? String "aggregate") == path do throw "it is another aggregate's"
    unless (← nameStr (← binding.getObjVal? "module")) == mod do throw "it is another module's"
    unless (← binding.getObjValAs? String "sha256") == linked do
      throw s!"it records the digest {← binding.getObjValAs? String "sha256"}, but {linked} was \
        linked"
    let inv ← binding.getObjVal? "inventory"
    let ev ← (← binding.getObjVal? "evidence").getArr?
    return ((← (← binding.getObjVal? "records").getObjValAs? String "sha256" : String),
      (← inv.getObjValAs? String "path" : String), (← inv.getObjValAs? String "sha256" : String),
      (← (← binding.getObjVal? "members").getObjValAs? String "sha256" : String),
      ← ev.mapM fun e => do
        return ((← e.getObjValAs? String "symbol" : String), (← e.getObjValAs? String "evidence" : String),
          (← e.getObjValAs? String "sha256" : String)))
  let membersBytes ← try IO.FS.readBinFile (dir / "members.json") catch e =>
    throw s!"imagecheck: cannot read the member record of `{path}`: {e}"
  unless (← sha256Bytes membersBytes) == bMembers do
    throw s!"imagecheck: the member record of `{path}` is not the one its binding records"
  let some membersText := String.fromUTF8? membersBytes
    | throw s!"imagecheck: the member record of `{path}` is not UTF-8"
  let rec_ ← match Json.parse membersText with
    | .ok j => pure j
    | .error e => throw s!"imagecheck: the member record of `{path}` is not JSON: {e}"
  let entries ← lift s!"the member record of `{path}`" do
    unless (← rec_.getObjValAs? String "schema") == "asm_extern.members" &&
      (← rec_.getObjValAs? Nat "version") == 1 do throw "not a member record, version 1"
    unless (← rec_.getObjValAs? String "aggregate") == path do throw "it is another aggregate's"
    unless (← rec_.getObjValAs? String "sha256") == linked do
      throw s!"it records the digest {← rec_.getObjValAs? String "sha256"}, but {linked} was linked"
    (← rec_.getObjVal? "members").getArr?
  let mut members := #[]
  for m in entries do
    let (sym, member, memberSha, size) ← lift s!"the member record of `{path}`" do
      unless (← m.getObjValAs? String "section") == s!".text.{← m.getObjValAs? String "symbol"}" do
        throw "a member's section is not `.text.S`"
      return (← m.getObjValAs? String "symbol", ← m.getObjValAs? String "member",
        ← m.getObjValAs? String "memberSha256", ← m.getObjValAs? Nat "size")
    let evFile := (System.FilePath.mk member).withExtension "evidence.json"
    let some (_, _, evSha) := bEvidence.find? fun (s, f, _) => s == sym && f == evFile.toString
      | throw s!"imagecheck: the binding of `{path}` has no evidence for `{sym}`"
    let evBytes ← try IO.FS.readBinFile evFile catch e =>
      throw s!"imagecheck: cannot read the evidence {evFile}: {e}"
    unless (← sha256Bytes evBytes) == evSha do
      throw s!"imagecheck: the evidence of `{sym}` is not the one the binding of `{path}` records"
    let ev ← match Json.parse (String.fromUTF8? evBytes |>.getD "") with
      | .ok j => pure j
      | .error e => throw s!"imagecheck: the evidence {evFile} is not JSON: {e}"
    let (bytes, fallback, gate) ← lift s!"the evidence of `{sym}`" do
      unless (← ev.getObjValAs? String "schema") == "asm_extern.evidence" &&
        (← ev.getObjValAs? Nat "version") == 1 do throw "not evidence, version 1"
      unless (← ev.getObjValAs? String "symbol") == sym do throw "it is another routine's"
      unless (← ev.getObjValAs? String "object") == member do throw "it is another object's"
      unless (← ev.getObjValAs? String "objectSha256") == memberSha do
        throw "its object digest is not the member's"
      let some bytes := unhex (← ev.getObjValAs? String "bytes") | throw "bad bytes"
      unless bytes.size == size && (← ev.getObjValAs? Nat "size") == size do throw "bad size"
      let fallback ← match ev.getObjVal? "fallback" with
        | .error _ => pure none
        | .ok fb => pure (some (← fb.getObjValAs? String "symbol", ← fb.getObjValAs? Nat "offset"))
      let gate ← match ev.getObjVal? "gate" with
        | .error _ => pure none
        | .ok g => pure (some (← g.getObjValAs? String "symbol", ← g.getObjValAs? Nat "offset"))
      return (bytes, fallback, gate)
    members := members.push { symbol := sym, member, bytes, fallback, gate }
  unless bEvidence.size == members.size do
    throw s!"imagecheck: the binding of `{path}` lists other evidence than its member record"
  return ({ module := mod, path, members, recordsSha256 := bRecords }, bInvPath, bInvSha)

def placedJson (p : Placed) : Json :=
  .mkObj [("symbol", p.routine.symbol), ("module", p.routine.module), ("decl", p.routine.decl),
    ("certificate", p.routine.certificate), ("typeHash", p.routine.typeHash),
    ("address", hex p.address), ("size", p.size), ("aggregate", p.aggregate),
    ("member", p.member)]

def routineJson (r : Routine) : Json :=
  .mkObj [("symbol", r.symbol), ("module", r.module), ("decl", r.decl),
    ("certificate", r.certificate), ("typeHash", r.typeHash)]

/-- The linker's input trace (`--trace`): every input file, and every archive member as
`archive(member)`, each once. Other lines (the garbage-collection report, the symbol trace) are
skipped. -/
def traceInputs (out : String) : IO (Array (String × Option String)) := do
  let mut seen : Std.HashSet (String × Option String) := {}
  let mut r := #[]
  for line in out.splitOn "\n" do
    if line.isEmpty || line.startsWith "removing unused section " || (line.splitOn ": ").length > 1 then
      continue
    let entry ← if line.endsWith ")" && !(← System.FilePath.pathExists line) then do
        let parts := line.splitOn "("
        let mem := parts.getLast!
        pure ("(".intercalate parts.dropLast, some (String.ofList (mem.toList.dropLast)))
      else pure (line, none)
    unless seen.contains entry do
      seen := seen.insert entry
      r := r.push entry
  return r

/-- The ASCII text of bytes `[a, b)` of `bs`, without trailing spaces. -/
def asciiField (bs : ByteArray) (a b : Nat) : String :=
  String.ofList <| (((bs.extract a b).toList.map (Char.ofNat ·.toNat)).reverse.dropWhile (· == ' ')).reverse

/-- The members of a GNU (or BSD) `ar` archive whose names are in `wanted`, as
`(name, offset, size)`: every member of each such name, not only the first. -/
def archiveMembers (b : ByteArray) (wanted : Std.HashSet String) :
    Except String (Array (String × Nat × Nat)) := do
  unless b.size ≥ 8 && b.extract 0 8 == "!<arch>\n".toUTF8 do
    throw "it is not an `ar` archive (thin archives are not supported)"
  let mut off := 8
  let mut longNames := ByteArray.empty
  let mut out := #[]
  while off < b.size do
    unless off + 60 ≤ b.size do throw s!"a member header at {off} is outside the file"
    unless b.get! (off + 58) == 0x60 && b.get! (off + 59) == 0x0a do
      throw s!"the member header at {off} is malformed"
    let some size := (asciiField b (off + 48) (off + 58)).toNat?
      | throw s!"the member header at {off} has no size"
    let mut data := off + 60
    unless data + size ≤ b.size do throw s!"the member at {off} is outside the file"
    let next := data + size + size % 2
    let raw := asciiField b off (off + 16)
    let mut dataSize := size
    let name? : Option String ←
      if raw == "/" || raw == "/SYM64/" then pure none
      else if raw == "//" then
        longNames := b.extract data (data + size)
        pure none
      else if raw.startsWith "#1/" then do
        let some n := (String.ofList (raw.toList.drop 3)).toNat? | throw s!"bad BSD name at {off}"
        unless n ≤ size do throw s!"bad BSD name at {off}"
        let nm := String.ofList <| ((b.extract data (data + n)).toList.map (Char.ofNat ·.toNat)).takeWhile (· != '\x00')
        data := data + n
        dataSize := size - n
        pure (some nm)
      else if raw.startsWith "/" then do
        let some i := (String.ofList (raw.toList.drop 1)).toNat? | throw s!"bad long name at {off}"
        unless i < longNames.size do throw s!"the long name of the member at {off} is outside `//`"
        let cs := ((longNames.extract i longNames.size).toList.map (Char.ofNat ·.toNat)).takeWhile (· != '\n')
        pure (some (String.ofList (if cs.getLast? == some '/' then cs.dropLast else cs)))
      else
        let cs := raw.toList
        pure (some (String.ofList (if cs.getLast? == some '/' then cs.dropLast else cs)))
    if let some nm := name? then
      if wanted.contains nm then out := out.push (nm, data, dataSize)
    off := next
  return out

/-- Every link input of the trace (files, and archive members) other than the checked aggregates
and caller objects has no symbol with the reserved prefix in any symbol table, defined or
undefined, at any binding; a checked caller object has only undefined, globally bound ones
(references, not weak), each a routine that its C file names as an identifier (whose prototype
`check` compares); a checked aggregate has only definitions of its own members. The symbol trace
(`-y`) is not relied on for this: LLD does not report a weak definition that loses, or the
references from it.

Fallback symbols: the aggregate of a routine with a fallback symbol `F` may also have `F`
undefined and global (the reference of its one relocation); the caller object of the routine's
module, and no other input, may also define `F`, globally, as a function its C file names; and
each fallback symbol of a routine of the image is defined exactly once among all inputs.

The flag object (`flags`): the trace lists it, and its bytes are `CpuFlags.object`, so its
symbols are the flags and the initializer; an aggregate may also have a flag undefined, global
and hidden, if one of its members is gated on it. -/
def checkInputs (inputs : Array (String × Option String)) (aggregates : Array Aggregate)
    (callers : Array Caller) (routines : Array Routine) (flags : Option String := none) :
    ExceptT String IO Unit := do
  let syms (what : String) (b : ByteArray) : ExceptT String IO (Array Elf.Sym) :=
    lift s!"the link input {what}" (Elf.fileSymbolsWithPrefix b symPrefix)
  let bind (n : Nat) : String := match n with
    | 0 => "local" | 1 => "global" | 2 => "weak" | _ => s!"binding {n}"
  let mut archives : Std.HashMap String (Std.HashSet String) := {}
  let mut fallbackDefs : Array String := #[]
  -- The trace must list the checked objects (so that it is the trace of this link).
  for a in aggregates do
    unless inputs.contains (a.path, none) do
      throw s!"imagecheck: the linker's input trace does not list the aggregate {a.path}"
  for c in callers do
    unless inputs.contains (c.object, none) do
      throw s!"imagecheck: the linker's input trace does not list the caller object {c.object}"
  if let some f := flags then
    unless inputs.contains (f, none) do
      throw s!"imagecheck: the linker's input trace does not list the flag object {f}"
  for (file, mem?) in inputs do
    match mem? with
    | some m => archives := archives.insert file ((archives.getD file {}).insert m)
    | none =>
      let b ← try IO.FS.readBinFile file catch e =>
        throw s!"imagecheck: cannot read the link input {file}: {e}"
      if b.size ≥ 8 && b.extract 0 8 == "!<arch>\n".toUTF8 then continue  -- only its members count
      -- The flag object: its bytes are `CpuFlags.object` (compared in `run`).
      if flags == some file then
        unless b == CpuFlags.object do
          throw s!"imagecheck: the link input {file} is not the flag object"
        continue
      let ss ← syms file b
      if let some agg := aggregates.find? (·.path == file) then
        for x in ss do
          if x.shndx == Elf.SHN_UNDEF && x.bind == 1 &&
              agg.members.any (·.fallback.map (·.1) == some x.name) then continue
          -- The gate's flag: undefined, global and hidden (the reference of its relocation).
          if x.shndx == Elf.SHN_UNDEF && x.bind == 1 && x.vis == 2 &&
              agg.members.any (·.gate.map (·.1) == some x.name) then continue
          unless x.shndx != Elf.SHN_UNDEF && agg.members.any (·.symbol == x.name) do
            throw s!"imagecheck: the aggregate {file} has the symbol `{x.name}`, which is not one \
              of its routines' definitions"
      else if let some c := callers.find? (·.object == file) then
        for x in ss do
          if let some r := routines.find? (·.fallback == some x.name) then
            if x.shndx != Elf.SHN_UNDEF then
              unless r.module == c.module do
                throw s!"imagecheck: the caller object {file} of `{c.module}` defines `{x.name}`, \
                  the fallback symbol of `{r.symbol}`, which belongs to `{r.module}`"
              unless x.bind == 1 && x.type == 2 && (cSymbols c.cText).contains x.name do
                throw s!"imagecheck: the definition of the fallback symbol `{x.name}` in {file} \
                  is not a global function that its C file {c.cFile} names"
              fallbackDefs := fallbackDefs.push x.name
              continue
          unless x.shndx == Elf.SHN_UNDEF && x.bind == 1 do
            throw s!"imagecheck: the caller object {file} has the symbol `{x.name}` \
              ({if x.shndx == Elf.SHN_UNDEF then "undefined" else "defined"}, {bind x.bind}): \
              a caller may only reference a routine, by a global undefined symbol"
          unless (cSymbols c.cText).contains x.name do
            throw s!"imagecheck: the caller object {file} references `{x.name}`, but its C file \
              {c.cFile} does not name it"
      else
        if let some x := ss[0]? then
          throw s!"imagecheck: the link input {file} has the symbol `{x.name}` \
            ({if x.shndx == Elf.SHN_UNDEF then "undefined" else "defined"}, {bind x.bind}), but \
            it is neither a checked aggregate nor a checked caller object"
  for (file, wanted) in archives.toArray do
    let b ← try IO.FS.readBinFile file catch e =>
      throw s!"imagecheck: cannot read the link input {file}: {e}"
    let ms ← lift s!"the archive {file}" (archiveMembers b wanted)
    for w in wanted do
      unless ms.any (·.1 == w) do
        throw s!"imagecheck: the archive {file} has no member `{w}`, which the linker's trace lists"
    for (nm, off, size) in ms do
      let ss ← syms s!"{file}({nm})" (b.extract off (off + size))
      if let some x := ss[0]? then
        throw s!"imagecheck: the link input {file}({nm}) has the symbol `{x.name}` \
          ({if x.shndx == Elf.SHN_UNDEF then "undefined" else "defined"}, {bind x.bind}), but it \
          is neither a checked aggregate nor a checked caller object"
  for r in routines do
    let some fb := r.fallback | continue
    let n := (fallbackDefs.filter (· == fb)).size
    unless n == 1 do
      throw s!"imagecheck: the link inputs define the fallback symbol `{fb}` of `{r.symbol}` \
        {n} times, not once, in the caller object of `{r.module}`"

def run (reqFile : System.FilePath) : ExceptT String IO Unit := do
  let req ← readJson "the request" reqFile
  let field {α} [FromJson α] (k : String) : ExceptT String IO α :=
    lift "the request" (req.getObjValAs? α k)
  let opt (k : String) : ExceptT String IO (Option String) :=
    match req.getObjVal? k with
    | .ok .null | .error _ => pure none
    | .ok j => lift "the request" (j.getStr? |>.map some)
  unless (← field (α := String) "schema") == "asm_extern.imagecheck-request" &&
    (← field (α := Nat) "version") == 1 do throw "imagecheck: not an image-check request, version 1"
  let name : String ← field "name"
  let imageFile : String ← field "image"
  let image ← try IO.FS.readBinFile imageFile catch e =>
    throw s!"imagecheck: cannot read the image {imageFile}: {e}"
  let map? ← match ← opt "map" with
    | some f => pure (some (← try IO.FS.readFile f catch e =>
        throw s!"imagecheck: cannot read the link map {f}: {e}"))
    | none => pure none
  let linkerOutput ← match ← opt "linkerOutput" with
    | some f => try IO.FS.readFile f catch e =>
        throw s!"imagecheck: cannot read the linker output {f}: {e}"
    | none => pure ""
  let (routines, recordDigests) ← match ← opt "scan" with
    | some d => scanRoutines (System.FilePath.mk d)
    | none => pure (#[], #[])
  let aggs ← ((← field (α := Array Json) "aggregates").mapM readAggregate)
  let aggregates := aggs.map (·.1)
  -- The library inventory each aggregate was checked against (its binding's) is one of those
  -- given, still has the recorded digest, lists the same record digest for the module, and the
  -- same routines as the scan.
  let libInvFiles ← field (α := Array String) "libraryInventories"
  for (agg, invPath, invSha) in aggs do
    unless libInvFiles.contains invPath do
      throw s!"imagecheck: the aggregate of `{agg.module}` was checked against the inventory \
        {invPath}, which is not a library inventory of this image"
    let bytes ← try IO.FS.readBinFile invPath catch e =>
      throw s!"imagecheck: cannot read the library inventory {invPath}: {e}"
    unless (← sha256Bytes bytes) == invSha do
      throw s!"imagecheck: the library inventory {invPath} is not the one the aggregate of \
        `{agg.module}` was checked against"
    let inv ← match Json.parse (String.fromUTF8? bytes |>.getD "") with
      | .ok j => pure j
      | .error e => throw s!"imagecheck: the library inventory {invPath} is not JSON: {e}"
    let recSha ← lift "a library inventory" do
      let rs ← (← inv.getObjVal? "records").getArr?
      let some r ← rs.findM? fun r => do return (← nameStr (← r.getObjVal? "module")) == agg.module
        | throw s!"it does not list `{agg.module}`"
      r.getObjValAs? String "sha256"
    unless recSha == agg.recordsSha256 do
      throw s!"imagecheck: the library inventory {invPath} lists other records of `{agg.module}` \
        than the aggregate's binding"
    let lib ← lift "a library inventory" (inventoryRoutines inv agg.module)
    let scan := (routines.filter (·.module == agg.module)).map fun r =>
      (r.symbol, r.certificate, r.typeHash)
    unless lib == scan do
      throw s!"imagecheck: the routines of `{agg.module}` in its library's inventory are not \
        those the reader found when it read every module of the image"
  let callers ← (← field (α := Array Json) "callers").mapM fun c => do
    let (mod, object, cFile) ← lift "the request" do
      return (← nameStr (← c.getObjVal? "module"), ← c.getObjValAs? String "object",
        (← c.getObjValAs? String "c" : String))
    let cText ← try IO.FS.readFile cFile catch e =>
      throw s!"imagecheck: cannot read the C file {cFile}: {e}"
    return ({ module := mod, object, cFile, cText } : Caller)
  -- The flag object, if linked: exactly the bytes `AsmExtern.CpuFlags.object`.
  let flags ← opt "flags"
  if let some f := flags then
    let bytes ← try IO.FS.readBinFile f catch e =>
      throw s!"imagecheck: cannot read the flag object {f}: {e}"
    unless bytes == CpuFlags.object do
      throw s!"imagecheck: the flag object {f} is not the fixed object `AsmExtern.CpuFlags.object`"
  let inp : Input :=
    { name, image, map?, linkerOutput, routines, flags, recordDigests, aggregates, callers }
  let report ← match check inp with
    | .ok r => pure r
    | .error e => throw e
  -- Every link input's symbol tables (when the request has the linker's output).
  unless linkerOutput.isEmpty do
    checkInputs (← traceInputs linkerOutput) aggregates callers inp.routines flags
  let link := (req.getObjVal? "link").toOption.getD .null
  let out := Json.mkObj [("schema", "asm_extern.image"), ("version", (1 : Nat)),
    ("name", name), ("target", (req.getObjVal? "target").toOption.getD .null),
    ("toolchain", (req.getObjVal? "toolchain").toOption.getD .null),
    ("image", imageFile), ("sha256", ← sha256Bytes image),
    ("kind", report.kind), ("shstk", report.shstk), ("status", "image-checked"),
    ("routines", .arr (report.retained.map placedJson)),
    ("discarded", .arr (report.discarded.map routineJson)),
    ("link", link)]
  let reportFile : String ← field "report"
  IO.FS.writeFile reportFile (out.pretty ++ "\n")
  IO.println s!"asm_extern_imagecheck: `{name}` is image-checked: {report.retained.size} \
    routine(s) in the image, {report.discarded.size} discarded by the linker; \
    {report.kind}; SHSTK-marked: {if report.shstk then "yes" else "no"}"

end AsmExtern.ImageCheckMain

def main (args : List String) : IO UInt32 := do
  let [req] := args | do
    IO.eprintln "usage: asm_extern_imagecheck <request.json>"
    return 2
  match ← (AsmExtern.ImageCheckMain.run req).run with
  | .ok () => return 0
  | .error e => IO.eprintln e; return 1
