/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lean.Replay
import Lean.Util.Path
import Lean.Data.Json

/-!
# `asm_extern_replay`: logical replay of certificates against the pinned modules

```
asm_extern_replay --sysroot DIR --base FILE --inventory FILE [--parts FILE] [--record FILE] MODULE
```

re-checks, in the kernel, the certificates that the reader's inventory `FILE` lists for `MODULE`:

1. It builds a *base environment* by importing only the pinned trusted modules, `Init`, `Std`,
   `Lean`, `Kraken`, `LeanObjectModel` and `AsmExtern`, from explicit locations: the toolchain at
   `--sysroot`, and exactly the `.olean` parts that the file given by `--base` names for every
   other module the base imports (`lake run asm_extern_replay` writes it from Lake's build results
   of the modules of the `hardwarefloat`, `Kraken`, `lean_object_model` and `asm_extern` packages
   of the workspace, built from the revisions pinned in `lake-manifest.json`; `Kraken` imports
   `hardwarefloat`'s `X86Float` modules, which import its `IEEEFloat` ones, and `AsmExtern`
   states its object arguments with `lean_object_model`'s `LeanObjectModel`). With Lake's artifact
   cache, these parts are files of the cache, not of the packages' build directories. `LEAN_PATH`
   plays no part in this, and a module of the base that is neither the toolchain's nor named in
   the file is an error.
2. It imports `MODULE` separately (all parts, private ones included): with `--parts FILE` (the
   reader request beside the inventory, which `lake run asm_extern_replay` passes), from exactly
   the `.olean` files of Lake's build results that the request names (for the modules of the base,
   the base's), and otherwise through `LEAN_PATH`; and
   requires every module of the base that `MODULE` imports, transitively, to resolve to the same
   `.olean` parts (the main file and its `.server` and `.private` parts, as Lean finds them, each
   with symbolic links resolved) as in the base. So the target cannot bring its own copy of a
   pinned module.
3. It takes the certificates from the inventory (`asm_extern_read`'s, of a library or of a linked
   image), not by their name: `MODULE` must be one the reader audited, each certificate the
   inventory lists for it must be a theorem of `MODULE` whose type has the hash the inventory
   records, and a theorem of `MODULE` named `…._asm_verified` that the inventory does not list is
   an error. Every `.olean` part of the target outside the toolchain must be one the inventory
   lists, with the same SHA-256: so the replayed modules are the ones the reader read.
4. It collects the dependency closure of each certificate: the constants used by types and
   values, plus each inductive's constructors and recursors. A closure constant that is in the
   base environment must be *identical* to the base one. Every other closure constant is replayed
   into the base environment with `Environment.replay`, the kernel replay of the toolchain's
   `leanchecker`.
5. On the resulting kernel environment, it walks each theorem's closure again (no precomputed
   summaries), checks that the theorem states `AsmExtern.Certified`, or
   `AsmExtern.CertifiedInPlace` for an in-place routine, possibly under
   the premise `System.Platform.numBits = 64`, and requires that the only axioms are `propext`,
   `Classical.choice` and `Quot.sound`.
6. With `--record FILE`, it writes a replay record: the inventory and its SHA-256, the
   certificate names, a hash of each certificate's type (`Expr.hash`), the toolchain's version and
   commit, and the path and SHA-256 of every `.olean` part loaded into the base or the target, the
   toolchain's own included.

What this removes is one specific trust: that no declaration in a certificate's closure skipped
kernel checking (for example under `debug.skipKernelTC`). A declaration that skipped its check
and is ill-typed is rejected. It checks kernel validity and axioms only. That the certificates
have the canonical shape the attribute generates is the reader's check, and that they are the
ones of the assembly actually linked is the image check's; `lake run asm_extern_replay --image`
binds the records to an image-checked image (its inventory, `.olean` digests and ELF digest). Run
it as one process per module (`lake run asm_extern_replay` does).
-/

open Lean

namespace AsmExtern.Replay

/-- The pinned trusted modules. -/
def pinnedModules : Array Name := #[`Init, `Std, `Lean, `Kraken, `LeanObjectModel, `AsmExtern]

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The statements a certificate may have: `Certified`, and `CertifiedInPlace` for a routine that
updates its owned argument in place. -/
def certificateKinds : List Name := [`AsmExtern.Certified, `AsmExtern.CertifiedInPlace]

/-- A certificate's statement without the premise `System.Platform.numBits = 64 → …` that a
signature with `USize` or `ISize` gives it (`AsmExtern.Manifest.certifiedBody`, rebuilt here
since this tool imports only `Lean`). -/
def certifiedBody (ty : Expr) : Expr :=
  let premise := mkApp3 (mkConst `Eq [1]) (mkConst `Nat) (mkConst `System.Platform.numBits)
    (mkNatLit 64)
  match ty with
  | .forallE _ a b _ => if a == premise && !b.hasLooseBVars then b else ty
  | _ => ty

/-- The constants a constant depends on, for the closure: those of its type and value, and the
members of its inductive family. -/
def deps (ci : ConstantInfo) : List Name :=
  let used := ci.getUsedConstantsAsSet.toList
  match ci with
  | .inductInfo i => i.ctors ++ i.all ++ used
  | .ctorInfo c => c.induct :: used
  | .recInfo r => r.all ++ used
  | _ => used

/-- The dependency closure of `roots`, looked up with `find?`. -/
def closure (find? : Name → Option ConstantInfo) (roots : List Name) :
    Except String (Std.HashMap Name ConstantInfo) := do
  let mut todo := roots
  let mut seen : Std.HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let some ci := find? n | throw s!"unknown constant `{n}` in the closure of {roots}"
    seen := seen.insert n ci
    todo := deps ci ++ todo
  return seen

/-- The `.olean` parts of the module whose main file Lean opens at `olean` (as found in the search
path): `olean`, and the `.server` and `.private` parts that exist beside it, which is where Lean
looks for them. Each path is canonicalized separately (symbolic links resolved). -/
def oleanParts (olean : System.FilePath) : IO (Array System.FilePath) := do
  let mut parts := #[]
  for p in [olean, olean.addExtension "server", olean.addExtension "private"] do
    if ← p.pathExists then parts := parts.push (← IO.FS.realPath p)
  return parts

/-- Whether `p` is `root` or inside it, comparing path components (both canonical). -/
def isWithin (root p : System.FilePath) : Bool :=
  let r := root.components.filter (· ≠ "")
  (p.components.filter (· ≠ "")).take r.length == r

/-- SHA-256 digests of `files`, computed by `sha256sum`. -/
def sha256 (files : Array System.FilePath) : IO (Array (System.FilePath × String)) := do
  let mut out := #[]
  for i in [0:(files.size + 499) / 500] do
    let chunk := files.extract (500 * i) (500 * i + 500)
    let r ← IO.Process.output { cmd := "sha256sum", args := chunk.map (·.toString) }
    unless r.exitCode == 0 do throw <| .userError s!"sha256sum failed: {r.stderr}"
    let lines := (r.stdout.splitOn "\n").filter (· ≠ "")
    unless lines.length == chunk.size do throw <| .userError "sha256sum: unexpected output"
    out := out ++ chunk.zip ((lines.map fun l => (l.splitOn " ").headD "").toArray)
  return out

structure Options where
  record : Option System.FilePath := none
  inventory : Option System.FilePath := none
  sysroot : Option System.FilePath := none
  base : Option System.FilePath := none
  parts : Option System.FilePath := none
  module : Option Name := none

def parseArgs : List String → Options → Except String Options
  | [], o => pure o
  | "--record" :: f :: rest, o => parseArgs rest { o with record := some f }
  | "--inventory" :: f :: rest, o => parseArgs rest { o with inventory := some f }
  | "--sysroot" :: d :: rest, o => parseArgs rest { o with sysroot := some d }
  | "--base" :: f :: rest, o => parseArgs rest { o with base := some f }
  | "--parts" :: f :: rest, o => parseArgs rest { o with parts := some f }
  | m :: rest, o =>
    if m.startsWith "-" then throw s!"unknown option {m}"
    else if o.module.isSome then throw "exactly one module expected"
    else parseArgs rest { o with module := some m.toName }

def usage : String :=
  "usage: asm_extern_replay --sysroot DIR --base FILE --inventory FILE [--parts FILE] \
    [--record FILE] MODULE"

/-- The canonical `.olean` parts of every module of `env`: those given in `arts` (with symbolic
links resolved), or as found in the current search path. -/
def oleanFiles (env : Environment) (arts : Std.HashMap Name (Array System.FilePath) := {}) :
    IO (Std.HashMap Name (Array System.FilePath)) := do
  let mut files := {}
  for m in env.header.moduleNames do
    match arts[m]? with
    | some ps => files := files.insert m (← ps.mapM IO.FS.realPath)
    | none => files := files.insert m (← oleanParts (← findOLean m))
  return files

/-- A name, as the reader encodes it (`AsmExtern.Manifest.encName`). -/
def decName (j : Json) : Except String Name := do
  (← j.getArr?).foldlM (init := .anonymous) fun n c => do
    match c with
    | .str s => pure (n.str s)
    | _ =>
      let some k := (← c.getObjValAs? String "num").toNat? | throw "bad name component"
      pure (n.num k)

/-- The `.olean` parts of each module, from a reader request (`asm_extern_read`'s, whose
inventory is the one given; `schema` is `asm_extern.read-request`) or from the base file of `lake
run asm_extern_replay` (a module parts file, `asm_extern.module-parts`): the exact files Lake's
build results named, so that the modules are imported from them rather than from wherever the
search path finds a module. -/
def readParts (file : System.FilePath) (schema : String) (what : String) :
    IO (Std.HashMap Name (Array System.FilePath)) := do
  let j ← IO.ofExcept <| Json.parse (← IO.FS.readFile file)
  let r : Except String _ := do
    unless (← j.getObjValAs? String "schema") == schema do
      throw s!"not {what}"
    (← (← j.getObjVal? "modules").getArr?).mapM fun m => do
      return (← decName (← m.getObjVal? "module"),
        ← (← (← m.getObjVal? "parts").getArr?).mapM fun p => do
          return System.FilePath.mk (← p.getObjValAs? String "path"))
  let mods ← IO.ofExcept (r.mapError (s!"{what} {file}: " ++ ·))
  return .ofList mods.toList

/-- What the inventory says about `mod`: whether the reader audited it, the certificates it lists
for it (with their type hashes), and the digest of every `.olean` part the reader read, by
canonical path. -/
def readInventory (file : System.FilePath) (mod : Name) :
    IO (Bool × Array (Name × String) × Std.HashMap System.FilePath String) := do
  let j ← IO.ofExcept <| Json.parse (← IO.FS.readFile file)
  let r : Except String _ := do
    unless (← j.getObjValAs? String "schema") == "asm_extern.inventory" &&
      (← j.getObjValAs? Nat "version") == 1 do throw "not an inventory, version 1"
    let audited ← (← (← j.getObjVal? "records").getArr?).anyM fun r => do
      return (← decName (← r.getObjVal? "module")) == mod
    let certs ← (← (← j.getObjVal? "routines").getArr?).filterMapM fun r => do
      if (← decName (← r.getObjVal? "module")) == mod then
        return some (← decName (← r.getObjVal? "certificate"), ← r.getObjValAs? String "typeHash")
      else return none
    let imports ← (← (← j.getObjVal? "imports").getArr?).mapM fun i => do
      return ((← i.getObjValAs? String "path" : String), (← i.getObjValAs? String "sha256" : String))
    return (audited, certs, imports)
  let (audited, certs, imports) ← IO.ofExcept (r.mapError (s!"the inventory {file}: " ++ ·))
  let mut digests := {}
  for (p, d) in imports do
    digests := digests.insert (← IO.FS.realPath p) d
  return (audited, certs, digests)

unsafe def run (opts : Options) (mod : Name) : IO UInt32 := do
  let some sysroot := opts.sysroot
    | throw <| .userError s!"the toolchain is not given (--sysroot)\n{usage}"
  let some invFile := opts.inventory
    | throw <| .userError s!"the reader's inventory is not given (--inventory)\n{usage}"
  let invSha := ((← sha256 #[invFile]).map (·.2))[0]!
  let (audited, listed, invDigests) ← readInventory invFile mod
  unless audited do
    IO.eprintln s!"asm_extern_replay: {mod} is not a module that the inventory {invFile} audited"
    return 1
  let some baseFile := opts.base
    | throw <| .userError s!"the parts of the pinned modules are not given (--base)\n{usage}"
  -- The base: the pinned modules, from the toolchain and the parts of the base file only.
  let baseParts ← readParts baseFile "asm_extern.module-parts" "a replay base"
  let baseArts : NameMap ImportArtifacts :=
    baseParts.fold (init := {}) fun a m ps => a.insert m (.ofArrays #[ps])
  let libDir ← getLibDir sysroot
  let libReal ← IO.FS.realPath libDir
  searchPathRef.set [libDir]
  let base ← importModules (pinnedModules.map ({ module := · })) {} (loadExts := false)
    (arts := baseArts)
  let baseFiles ← oleanFiles base baseParts
  -- A module of the base that the base file does not name must be the toolchain's.
  for m in base.header.moduleNames do
    unless baseParts.contains m do
      for p in baseFiles[m]?.getD #[] do
        unless isWithin libReal p do
          throw <| .userError s!"the pinned module `{m}` is imported from {p}, which is neither in \
            the base file {baseFile} nor the toolchain's"
  -- The target: with `--parts`, from exactly the files of the reader's request (the pinned
  -- modules still from the toolchain and the base's parts, so that they are the base's);
  -- otherwise through `LEAN_PATH`.
  let (target, targetFiles) ← match opts.parts with
    | some f =>
      let given ← readParts f "asm_extern.read-request" "the reader request"
      let mut arts := baseArts
      let mut own := baseParts
      for (m, ps) in given do
        unless baseFiles.contains m do
          arts := arts.insert m (.ofArrays #[ps])
          own := own.insert m ps
      let target ← importModules #[{ module := mod }] {} (loadExts := false) (arts := arts)
      pure (target, ← oleanFiles target own)
    | none =>
      initSearchPath sysroot
      let target ← importModules #[{ module := mod }] {} (loadExts := false)
      pure (target, ← oleanFiles target)
  let mut mismatched := 0
  for m in target.header.moduleNames do
    if let some b := baseFiles[m]? then
      let t := targetFiles[m]?.getD #[]
      unless t == b do
        IO.eprintln s!"asm_extern_replay: {mod} imports `{m}` from {t}, but the pinned module is \
          {b}"
        mismatched := mismatched + 1
  if mismatched > 0 then return 1
  -- The target's `.olean` parts outside the toolchain are the ones the reader read.
  let outside := (targetFiles.toArray.flatMap (·.2)).filter (!isWithin libReal ·)
  for (p, d) in ← sha256 outside do
    match invDigests[p]? with
    | some d' =>
      unless d == d' do
        IO.eprintln s!"asm_extern_replay: {mod}: {p} is not the file the reader read (its SHA-256 \
          was {d'} for the inventory, and is {d} now)"
        mismatched := mismatched + 1
    | none =>
      IO.eprintln s!"asm_extern_replay: {mod}: {p} is not among the files the inventory lists"
      mismatched := mismatched + 1
  if mismatched > 0 then return 1
  let some idx := target.getModuleIdx? mod
    | throw <| .userError s!"module {mod} not found"
  -- The certificates: the inventory's, and no other theorem of the module with the name.
  let mut failures := 0
  for (c, h) in listed do
    match target.find? c with
    | some (.thmInfo t) =>
      unless target.getModuleIdxFor? c == some idx do
        IO.eprintln s!"asm_extern_replay: the certificate `{c}` is not defined in {mod}"
        failures := failures + 1
      unless toString t.type.hash == h do
        IO.eprintln s!"asm_extern_replay: the type of `{c}` does not have the hash the inventory \
          records"
        failures := failures + 1
    | _ =>
      IO.eprintln s!"asm_extern_replay: the inventory lists `{c}`, which is not a theorem of {mod}"
      failures := failures + 1
  let certs := listed.map (·.1)
  let named := target.constants.map₁.fold (init := #[]) fun acc n _ =>
    if n.isStr && n.getString! == "_asm_verified" && target.getModuleIdxFor? n == some idx then
      acc.push n else acc
  for n in named do
    unless certs.contains n do
      IO.eprintln s!"asm_extern_replay: `{n}` of {mod} is not a certificate of the inventory"
      failures := failures + 1
  if failures > 0 then return 1
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  let mut closureSize := 0
  for c in certs do
    let cl ← match closure target.find? [c] with
      | .ok cl => pure cl
      | .error e => IO.eprintln s!"asm_extern_replay: {e}"; failures := failures + 1; continue
    closureSize := closureSize + cl.size
    for (n, ci) in cl do
      match base.find? n with
      | some ci' =>
        unless ci == ci' do
          IO.eprintln s!"asm_extern_replay: `{n}` in the closure of `{c}` differs from the pinned \
            declaration of the same name"
          failures := failures + 1
      | none => newConstants := newConstants.insert n ci
  if failures > 0 then return 1
  let kenv ← try base.toKernelEnv.replay newConstants
    catch e =>
      IO.eprintln s!"asm_extern_replay: {mod}: the kernel rejected a declaration in the closure \
        of its certificates: {e}"
      return 1
  -- The axiom audit, on the replayed environment, walking the closures again.
  for c in certs do
    match kenv.find? c with
    | some (.thmInfo t) =>
      let kind := (certifiedBody t.type).getAppFn.constName?.getD .anonymous
      unless certificateKinds.contains kind do
        IO.eprintln s!"asm_extern_replay: `{c}` does not state `AsmExtern.Certified` or \
          `AsmExtern.CertifiedInPlace`"
        failures := failures + 1
    | _ =>
      IO.eprintln s!"asm_extern_replay: `{c}` is not a theorem in the replayed environment"
      failures := failures + 1
    match closure kenv.find? [c] with
    | .error e => IO.eprintln s!"asm_extern_replay: {e}"; failures := failures + 1
    | .ok cl =>
      for (n, ci) in cl do
        if ci matches .axiomInfo _ then
          unless standardAxioms.contains n do
            IO.eprintln s!"asm_extern_replay: `{c}` depends on the axiom `{n}`"
            failures := failures + 1
  if failures > 0 then return 1
  IO.println s!"asm_extern_replay: {mod}: {certs.size} certificate(s), {newConstants.size} \
    constants replayed against the pinned modules ({closureSize} in the closures)"
  if let some file := opts.record then
    -- Every `.olean` part loaded, the toolchain's included, is hashed.
    let mut files := baseFiles
    for (m, f) in targetFiles do files := files.insert m f
    let mods := files.toArray.qsort (·.1.toString < ·.1.toString)
    let mut oleans := #[]
    let mut toolchainModules := 0
    let digests : Std.HashMap System.FilePath String :=
      .ofList (← sha256 (mods.flatMap (·.2))).toList
    for (m, parts) in mods do
      let toolchain := parts.all (isWithin libReal ·)
      if toolchain then toolchainModules := toolchainModules + 1
      let parts := parts.map fun p => (p, digests.getD p "")
      oleans := oleans.push <| Json.mkObj [("module", toJson m.toString),
        ("base", toJson (baseFiles.contains m)), ("target", toJson (targetFiles.contains m)),
        ("toolchain", toJson toolchain),
        ("parts", toJson (parts.map fun (p, h) => Json.mkObj
          [("path", toJson p.toString), ("sha256", toJson h)]))]
    let toolchain := Json.mkObj [("version", toJson Lean.versionString),
      ("githash", toJson Lean.githash), ("sysroot", toJson sysroot.toString),
      ("libDir", toJson libReal.toString),
      ("modules", toJson toolchainModules)]
    let certJson := certs.map fun c => Json.mkObj [("name", toJson c.toString),
      ("typeHash", toJson (toString ((target.find? c).map (·.type.hash)).get!))]
    let record := Json.mkObj [("schema", "asm_extern.replay"), ("version", 1),
      ("module", toJson mod.toString),
      ("inventory", Json.mkObj [("path", toJson invFile.toString), ("sha256", toJson invSha)]),
      ("pinned", toJson (pinnedModules.map (·.toString))),
      ("certificates", toJson certJson), ("toolchain", toolchain), ("oleans", toJson oleans)]
    if let some dir := file.parent then IO.FS.createDirAll dir
    IO.FS.writeFile file (record.pretty ++ "\n")
  return 0

end AsmExtern.Replay

open AsmExtern.Replay in
unsafe def main (args : List String) : IO UInt32 := do
  match parseArgs args {} with
  | .error e => IO.eprintln s!"{e}\n{usage}"; return 2
  | .ok { module := none, .. } => IO.eprintln usage; return 2
  | .ok opts@{ module := some mod, .. } =>
    try run opts mod
    catch e =>
      IO.eprintln s!"asm_extern_replay: {mod}: {e}"
      return 1
