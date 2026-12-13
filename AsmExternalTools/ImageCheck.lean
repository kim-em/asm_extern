/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternal.ImageCheck
import AsmExternal.Manifest
import AsmExternal.Sha256
import Lean.Data.Json

/-!
# `asm_extern_imagecheck`: the linked-image check (`docs/soundness.md` §9.3–9.5)

```
asm_extern_imagecheck <request.json>
```

`lake run asm_extern_imagecheck` writes the request after it has performed the checked link
(§3.4); the request can also be written by hand for an image linked elsewhere (the CET, binding
and constructed-ELF fixtures do this). It names:
- `name`, `image`: the image and the name used in messages;
- `map`, `linkerOutput` (optional): LLD's link map and the linker's standard output for the link
  (`--print-gc-sections` and the symbol trace `-y S` of every routine);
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
- `link`: a description of the link, copied into the report;
- `report`: where to write the report.

It then runs `AsmExternal.ImageCheck.check` on the image's bytes, read once, and, only if it
passes, writes the report: the image's SHA-256 (of those bytes), its kind, its SHSTK marking, and
every routine of the image, retained (with its address, size, aggregate and member) or discarded.
-/

open Lean AsmExternal AsmExternal.ImageCheck

namespace AsmExternal.ImageCheckMain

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
def scanRoutines (dir : System.FilePath) : ExceptT String IO (Array Routine) := do
  let inv ← readJson "the reader's inventory" (dir / "inventory.json")
  let records ← lift "the reader's inventory" do
    unless (← inv.getObjValAs? String "schema") == "asm_extern.inventory" &&
      (← inv.getObjValAs? Nat "version") == 2 do throw "not an inventory, version 2"
    (← inv.getObjVal? "records").getArr?
  let mut out := #[]
  for rec in records do
    let (mod, digest) ← lift "the reader's inventory" do
      return (← Manifest.decName (← rec.getObjVal? "module"), ← rec.getObjValAs? String "sha256")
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
                 cPrototype := ← r.getObjValAs? String "cPrototype" } : Routine)
  -- Exactly the inventory's routines.
  let invRs ← lift "the reader's inventory" do
    (← (← inv.getObjVal? "routines").getArr?).mapM fun r => do
      return (← r.getObjValAs? String "symbol", (← Manifest.decName (← r.getObjVal? "module")).toString,
        ← r.getObjValAs? String "typeHash")
  unless invRs == out.map (fun r => (r.symbol, r.module, r.typeHash)) do
    throw "imagecheck: the reader's records are not its inventory's routines"
  return out

/-- The routines a library inventory lists for `mod`: `(symbol, certificate, typeHash)`. -/
def inventoryRoutines (inv : Json) (mod : String) : Except String (Array (String × String × String)) := do
  let rs ← (← inv.getObjVal? "routines").getArr?
  let rs ← rs.filterM fun r => do return (← nameStr (← r.getObjVal? "module")) == mod
  rs.mapM fun r => do return (← r.getObjValAs? String "symbol",
    ← nameStr (← r.getObjVal? "certificate"), ← r.getObjValAs? String "typeHash")

def inventoryModules (inv : Json) : Except String (Array String) := do
  (← (← inv.getObjVal? "records").getArr?).mapM fun r => do nameStr (← r.getObjVal? "module")

/-- A linked aggregate, with its member record and evidence. -/
def readAggregate (j : Json) : ExceptT String IO Aggregate := do
  let (mod, path, linked) ← lift "the request" do
    return (← nameStr (← j.getObjVal? "module"), ← j.getObjValAs? String "path",
      ← j.getObjValAs? String "sha256")
  let bytes ← try IO.FS.readBinFile path catch e =>
    throw s!"imagecheck: cannot read the aggregate {path}: {e}"
  let now ← sha256Bytes bytes
  unless now == linked do
    throw s!"imagecheck: the aggregate `{path}` has changed since it was linked"
  let dir := (System.FilePath.mk path).parent.getD "."
  let rec_ ← readJson "the member record" (dir / "members.json")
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
    let ev ← readJson "the evidence" evFile
    let bytes ← lift s!"the evidence of `{sym}`" do
      unless (← ev.getObjValAs? String "schema") == "asm_extern.evidence" &&
        (← ev.getObjValAs? Nat "version") == 1 do throw "not evidence, version 1"
      unless (← ev.getObjValAs? String "symbol") == sym do throw "it is another routine's"
      unless (← ev.getObjValAs? String "object") == member do throw "it is another object's"
      unless (← ev.getObjValAs? String "objectSha256") == memberSha do
        throw "its object digest is not the member's"
      let some bytes := unhex (← ev.getObjValAs? String "bytes") | throw "bad bytes"
      unless bytes.size == size && (← ev.getObjValAs? Nat "size") == size do throw "bad size"
      return bytes
    members := members.push { symbol := sym, member, bytes }
  return { module := mod, path, members }

def placedJson (p : Placed) : Json :=
  .mkObj [("symbol", p.routine.symbol), ("module", p.routine.module), ("decl", p.routine.decl),
    ("certificate", p.routine.certificate), ("typeHash", p.routine.typeHash),
    ("address", hex p.address), ("size", p.size), ("aggregate", p.aggregate),
    ("member", p.member)]

def routineJson (r : Routine) : Json :=
  .mkObj [("symbol", r.symbol), ("module", r.module), ("decl", r.decl),
    ("certificate", r.certificate), ("typeHash", r.typeHash)]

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
  let routines ← match ← opt "scan" with
    | some d => scanRoutines (System.FilePath.mk d)
    | none => pure #[]
  let aggregates ← ((← field (α := Array Json) "aggregates").mapM readAggregate)
  -- The library inventories that produced the aggregates agree with the scan.
  let libInvs ← (← field (α := Array String) "libraryInventories").mapM fun f =>
    readJson "a library inventory" (System.FilePath.mk f)
  for agg in aggregates do
    let mut found := false
    for inv in libInvs do
      let mods ← lift "a library inventory" (inventoryModules inv)
      if mods.contains agg.module then
        found := true
        let lib ← lift "a library inventory" (inventoryRoutines inv agg.module)
        let scan := (routines.filter (·.module == agg.module)).map fun r =>
          (r.symbol, r.certificate, r.typeHash)
        unless lib == scan do
          throw s!"imagecheck: the routines of `{agg.module}` in its library's inventory are not \
            those the reader found when it read every module of the image"
    unless found do
      throw s!"imagecheck: no library inventory lists `{agg.module}`, whose aggregate was linked"
  let callers ← (← field (α := Array Json) "callers").mapM fun c => do
    let (mod, object, cFile) ← lift "the request" do
      return (← nameStr (← c.getObjVal? "module"), ← c.getObjValAs? String "object",
        (← c.getObjValAs? String "c" : String))
    let cText ← try IO.FS.readFile cFile catch e =>
      throw s!"imagecheck: cannot read the C file {cFile}: {e}"
    return ({ module := mod, object, cFile, cText } : Caller)
  let report ← match check { name, image, map?, linkerOutput, routines, aggregates, callers } with
    | .ok r => pure r
    | .error e => throw e
  let link := (req.getObjVal? "link").toOption.getD .null
  let out := Json.mkObj [("schema", "asm_extern.image"), ("version", (1 : Nat)),
    ("name", name), ("image", imageFile), ("sha256", ← sha256Bytes image),
    ("kind", report.kind), ("shstk", report.shstk), ("status", "image-checked"),
    ("routines", .arr (report.retained.map placedJson)),
    ("discarded", .arr (report.discarded.map routineJson)),
    ("link", link)]
  let reportFile : String ← field "report"
  IO.FS.writeFile reportFile (out.pretty ++ "\n")
  IO.println s!"asm_extern_imagecheck: `{name}` is image-checked: {report.retained.size} \
    routine(s) in the image, {report.discarded.size} discarded by the linker; \
    {report.kind}; SHSTK-marked: {if report.shstk then "yes" else "no"}"

end AsmExternal.ImageCheckMain

def main (args : List String) : IO UInt32 := do
  let [req] := args | do
    IO.eprintln "usage: asm_extern_imagecheck <request.json>"
    return 2
  match ← (AsmExternal.ImageCheckMain.run req).run with
  | .ok () => return 0
  | .error e => IO.eprintln e; return 1
