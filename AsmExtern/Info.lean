/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Attr
public meta import AsmExtern.Manifest
public meta import AsmExtern.Sha256
public meta import Lean.Elab.Command
public meta import Lean.Util.Path

/-!
# `#asm_extern_info foo`

Prints the manifest that `@[asm_extern]` recorded for `foo` (`AsmExtern.Manifest`): the
module, the symbol, the ISA baseline and the capabilities beyond it, the expected signature and
C prototype, the stack budget and stack argument words, the entry label, the prototype, the spec
and the certificate, for an in-place routine the owned register, the fallback symbol and its wrapper,
the `include_asm` inputs, and the emitted assembly with its SHA-256. It then reports
the build level that the build directories show for the routine:

* *object-checked*: the facet's evidence for the symbol exists in the defining module's build
  directory (`<build>/asm_extern/<module>/<symbol>.evidence.json`), the emitted source there has
  the manifest's SHA-256, the object has the SHA-256 the evidence records, and the expected record
  that the object check compared it with has the manifest's program;
* *image-checked*: in addition, an image record (`<build>/asm_extern/image/<kind>/<package>/<name>/
  image.json`, in the defining package's build directory or in that of the current workspace) has
  status `image-checked`, lists the symbol with the manifest's certificate, and is newer than the
  object;
* *replay-checked*: in addition, that image's `replay.json` has status `replay-checked` and is
  newer than the image record.

This is a report on the files, for the user: the build does not use it, and it checks nothing that
the checkers do not check again. The manifest is found in the environment, or, for a declaration
whose manifest is in the private part of an imported module (every manifest is, in a `module`),
in that module's `.olean.private` file. `set_option asm_extern.info.buildLevel false` omits the
build level, whose answer depends on what was built (the tests use it).
-/

open Lean Elab Command System

public section

namespace AsmExtern.Info

meta register_option asm_extern.info.buildLevel : Bool := {
  defValue := true
  descr := "`#asm_extern_info` reports the build level from the build directories"
}

/-- The text of the manifest `decl._asm_manifest`, from the environment or from the private part
of the module that defines `decl`. -/
meta def manifestText (decl : Name) : CoreM String := do
  let env ← getEnv
  let mname := decl ++ `_asm_manifest
  let ofValue (v : Expr) : CoreM String := do
    let .lit (.strVal s) := v.consumeMData
      | throwError "#asm_extern_info: `{mname}` is not a string literal"
    return s
  if let some (.defnInfo d) := env.find? mname then return ← ofValue d.value
  let some idx := env.getModuleIdxFor? decl
    | throwError "#asm_extern_info: `{decl}` has no manifest: it is not an `@[asm_extern]` \
        declaration"
  let mod := env.header.moduleNames[idx.toNat]!
  let olean ← findOLean mod
  let parts := #[olean, olean.addExtension "server", olean.addExtension "private"]
  unless ← parts.allM (·.pathExists) do
    throwError "#asm_extern_info: `{decl}` has no manifest in the environment, and `{mod}` has no \
      private part to read it from"
  let data ← readModuleDataParts parts
  for (d, _) in data do
    for c in d.constants do
      if c.name == mname then
        if let .defnInfo d := c then return ← ofValue d.value
  throwError "#asm_extern_info: `{decl}` has no manifest: it is not an `@[asm_extern]` declaration"

/-- The root build directory of the package that built `mod` (`<build>`, of
`<build>/lib/lean/<mod>.olean`), if its `.olean` is on the search path. -/
meta def buildDirOf (mod : Name) : IO (Option FilePath) := do
  let some root ← (← searchPathRef.get).findRootWithExt "olean" mod | return none
  return root.parent.bind (·.parent)

meta def readJson (p : FilePath) : IO (Option Json) := do
  unless ← p.pathExists do return none
  return (Json.parse (← IO.FS.readFile p)).toOption

meta def mtime (p : FilePath) : IO IO.FS.SystemTime := return (← p.metadata).modified

meta def sha256File (p : FilePath) : IO String :=
  return Sha256.hexDigest (← IO.FS.readBinFile p)

/-- The build level of the routine of `m`, with the files that show it, line by line. -/
meta def buildLevel (m : Manifest.Manifest) : IO (Array String) := do
  let some build ← buildDirOf m.module
    | return #["  build level: not built (no `.olean` of `" ++ toString m.module ++
        "` on the search path)"]
  let dir := build / "asm_extern" / toString m.module
  let evidence := dir / (m.symbol ++ ".evidence.json")
  let src := dir / (m.symbol ++ ".s")
  let some ev ← readJson evidence
    | return #[s!"  build level: not object-checked (no evidence at {evidence})"]
  unless ← src.pathExists do
    return #[s!"  build level: not object-checked (no emitted source at {src})"]
  unless (← sha256File src) == m.sourceSha256 do
    return #[s!"  build level: stale (the source at {src} is not the manifest's)"]
  let obj := (ev.getObjValAs? String "object").toOption.getD ""
  let objSha := (ev.getObjValAs? String "objectSha256").toOption.getD ""
  unless obj != "" && (← FilePath.pathExists obj) && (← sha256File obj) == objSha do
    return #[s!"  build level: stale (the object {obj} is not the one the evidence records)"]
  let some exp ← readJson (dir / (m.symbol ++ ".expected.json"))
    | return #[s!"  build level: not object-checked (no expected record in {dir})"]
  unless (exp.getObjVal? "program").toOption == (ObjCheck.Json.encProgram m.program).toOption do
    return #[s!"  build level: stale (the expected record in {dir} is not the manifest's program)"]
  let objTime ← mtime obj
  -- Image records, in the defining package's build directory and in the current workspace's.
  let mut roots := #[build]
  let here := (← IO.currentDir) / ".lake" / "build"
  if (← here.pathExists) then
    let here ← IO.FS.realPath here
    unless (← roots.mapM fun r => IO.FS.realPath r).contains here do roots := roots.push here
  let mut images : Array String := #[]
  let mut replays : Array String := #[]
  for r in roots do
    for kind in ["exe", "shared"] do
      let kdir := r / "asm_extern" / "image" / kind
      unless ← kdir.isDir do continue
      for pkg in ← kdir.readDir do
        unless ← pkg.path.isDir do continue
        for tgt in ← pkg.path.readDir do
          let rec_ := tgt.path / "image.json"
          let some img ← readJson rec_ | continue
          unless (img.getObjValAs? String "status").toOption == some "image-checked" do continue
          let routines := (img.getObjValAs? (Array Json) "routines").toOption.getD #[]
          let listed := routines.any fun j =>
            (j.getObjValAs? String "symbol").toOption == some m.symbol &&
            (j.getObjValAs? String "certificate").toOption == some (toString m.certificate)
          unless listed do continue
          unless (← mtime rec_) >= objTime do continue
          let what := s!"{kind} {pkg.fileName}/{tgt.fileName} ({tgt.path})"
          images := images.push what
          let some rp ← readJson (tgt.path / "replay.json") | continue
          if (rp.getObjValAs? String "status").toOption == some "replay-checked" &&
              (← mtime (tgt.path / "replay.json")) >= (← mtime rec_) then
            replays := replays.push what
  let level := if !replays.isEmpty then "replay-checked"
    else if !images.isEmpty then "image-checked" else "object-checked"
  let mut out := #[s!"  build level: {level}", s!"    object-checked: {evidence}"]
  for i in images do out := out.push s!"    image-checked: {i}"
  for i in replays do out := out.push s!"    replay-checked: {i}"
  return out

/-- A capability set as the report shows it: `none`, or the names (`bmi2, adx`). -/
meta def capsText (caps : Profile.Caps) : String :=
  if caps.isEmpty then "none" else ", ".intercalate (caps.map (·.name))

/-- The report, without the build level. -/
meta def describe (m : Manifest.Manifest) : Array String := Id.run do
  let sig := m.signature
  let stackArgs := sig.stackWords
  let param (p : Manifest.Param) := (if p.borrow then "@& " else "") ++ p.leanText
  let sigText := " → ".intercalate ((sig.params.map param).toList ++ [sig.resultParam.leanText])
  let mut out := #[
    s!"asm_extern: {m.decl}",
    s!"  module:      {m.module}",
    s!"  symbol:      {m.symbol}",
    s!"  ISA:         {Manifest.isa}, capabilities: {capsText m.caps}",
    s!"  signature:   {sigText}",
    s!"  C prototype: {m.cPrototype}",
    s!"  stack:       {m.stack} bytes, {stackArgs} stack argument words",
    s!"  entry:       {m.entry}",
    s!"  prototype:   {m.prototype}",
    s!"  spec:        {m.spec}",
    s!"  certificate: {m.certificate}"]
  if let some i := m.inPlace then
    let reg := ((ObjCheck.Json.reg64Names.find? (·.2 == i.owned)).map (·.1)).getD "?"
    out := out.push
      s!"  in place:    may update the owned `ByteArray` in `{reg}` in place, only when its count is 1"
    out := out.push s!"  fallback:    {i.fallback}, exported by {i.wrapper}"
  if m.inputs.isEmpty then out := out.push "  inputs:      none"
  for i in m.inputs do
    out := out.push s!"  input:       {i.path} (read by {i.module}), SHA-256 {i.sha256}"
  out := out.push s!"  source:      SHA-256 {m.sourceSha256}"
  return out

/-- `#asm_extern_info foo` prints the manifest of the `@[asm_extern]` declaration `foo`, the
assembly the build emits for it, and the build level that the build directories show. -/
syntax (name := asmExternInfo) "#asm_extern_info " ident : command

@[command_elab asmExternInfo] meta def elabAsmExternInfo : CommandElab := fun stx => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let text ← liftCoreM <| manifestText decl
  let m ← match Manifest.Manifest.parse text with
    | .ok m => pure m
    | .error e => throwError "#asm_extern_info: the manifest of `{decl}` does not decode: {e}"
  let mut out := describe m
  if asm_extern.info.buildLevel.get (← getOptions) then
    out := out ++ (← buildLevel m)
  out := out.push "" |>.push m.source.trimAsciiEnd.toString
  logInfo (String.intercalate "\n" out.toList)

end AsmExtern.Info
