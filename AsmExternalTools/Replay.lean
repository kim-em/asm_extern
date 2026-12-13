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
asm_extern_replay --sysroot DIR --base DIR… [--record FILE] MODULE
```

re-checks, in the kernel, the theorems named `…._asm_verified` defined in `MODULE`
(`docs/soundness.md`, §5.5):

1. It builds a *base environment* by importing only the pinned trusted modules, `Init`, `Std`,
   `Lean`, `Kraken` and `AsmExternal`, from explicit locations: the toolchain at `--sysroot`, and
   the build directories given by `--base` (`lake run asm_extern_replay` passes those of the
   `Kraken` and `asm_external` packages of the workspace, built from the revisions pinned in
   `lake-manifest.json`). `LEAN_PATH` plays no part in this.
2. It imports `MODULE` separately (all parts, private ones included), through `LEAN_PATH`, and
   requires every module of the base that `MODULE` imports, transitively, to resolve to the same
   `.olean` parts (the main file and its `.server` and `.private` parts, as Lean finds them, each
   with symbolic links resolved) as in the base. So the target cannot bring its own copy of a
   pinned module.
3. It collects the dependency closure of each such theorem: the constants used by types and
   values, plus each inductive's constructors and recursors. A closure constant that is in the
   base environment must be *identical* to the base one. Every other closure constant is replayed
   into the base environment with `Environment.replay`, the kernel replay of the toolchain's
   `leanchecker`.
4. On the resulting kernel environment, it walks each theorem's closure again (no precomputed
   summaries), checks that the theorem states `AsmExternal.Certified`, and requires that the only
   axioms are `propext`, `Classical.choice` and `Quot.sound`.
5. With `--record FILE`, it writes a replay record: the theorem names, a hash of each theorem's
   type (`Expr.hash`), the toolchain's version and commit (which identify the toolchain's own
   `.olean` files, those under the sysroot, under the assumption that the installation is not
   modified), and the path and SHA-256 of every other `.olean` part loaded into the base or the
   target.

What this removes is one specific trust: that no declaration in a certificate's closure skipped
kernel checking (for example under `debug.skipKernelTC`). A declaration that skipped its check
and is ill-typed is rejected. It is *theorem replay*: it selects theorems by the `_asm_verified`
suffix and checks their kernel validity and axioms only. It does not check that the attribute
produced them, that their statement has the canonical shape the attribute generates (a literal
program, the canonical instance), or that they correspond to the assembly actually linked: those
are the reader's checks (`asm_extern_read`, run by the build) and the image binding of PR 1f. Run it as one process per module
(`lake run asm_extern_replay` does).
-/

open Lean

namespace AsmExternal.Replay

/-- The pinned trusted modules. -/
def pinnedModules : Array Name := #[`Init, `Std, `Lean, `Kraken, `AsmExternal]

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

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
  if files.isEmpty then return #[]
  let out ← IO.Process.output { cmd := "sha256sum", args := files.map (·.toString) }
  unless out.exitCode == 0 do throw <| .userError s!"sha256sum failed: {out.stderr}"
  let lines := (out.stdout.splitOn "\n").filter (· ≠ "")
  unless lines.length == files.size do throw <| .userError "sha256sum: unexpected output"
  return files.zip ((lines.map fun l => (l.splitOn " ").headD "").toArray)

structure Options where
  record : Option System.FilePath := none
  sysroot : Option System.FilePath := none
  base : Array System.FilePath := #[]
  module : Option Name := none

def parseArgs : List String → Options → Except String Options
  | [], o => pure o
  | "--record" :: f :: rest, o => parseArgs rest { o with record := some f }
  | "--sysroot" :: d :: rest, o => parseArgs rest { o with sysroot := some d }
  | "--base" :: d :: rest, o => parseArgs rest { o with base := o.base.push d }
  | m :: rest, o =>
    if m.startsWith "-" then throw s!"unknown option {m}"
    else if o.module.isSome then throw "exactly one module expected"
    else parseArgs rest { o with module := some m.toName }

def usage : String :=
  "usage: asm_extern_replay --sysroot DIR --base DIR... [--record FILE] MODULE"

/-- The canonical `.olean` parts of every module of `env`, as found in the current search path. -/
def oleanFiles (env : Environment) : IO (Std.HashMap Name (Array System.FilePath)) := do
  let mut files := {}
  for m in env.header.moduleNames do
    files := files.insert m (← oleanParts (← findOLean m))
  return files

unsafe def run (opts : Options) (mod : Name) : IO UInt32 := do
  let some sysroot := opts.sysroot
    | throw <| .userError s!"the toolchain is not given (--sysroot)\n{usage}"
  if opts.base.isEmpty then
    throw <| .userError s!"no pinned package build directories are given (--base)\n{usage}"
  -- The base: the pinned modules, from the toolchain and the given directories only.
  let libDir ← getLibDir sysroot
  searchPathRef.set (libDir :: opts.base.toList)
  let base ← importModules (pinnedModules.map ({ module := · })) {} (loadExts := false)
  let baseFiles ← oleanFiles base
  -- The target, through `LEAN_PATH`.
  initSearchPath sysroot
  let target ← importModules #[{ module := mod }] {} (loadExts := false)
  let targetFiles ← oleanFiles target
  let mut mismatched := 0
  for m in target.header.moduleNames do
    if let some b := baseFiles[m]? then
      let t := targetFiles[m]?.getD #[]
      unless t == b do
        IO.eprintln s!"asm_extern_replay: {mod} imports `{m}` from {t}, but the pinned module is \
          {b}"
        mismatched := mismatched + 1
  if mismatched > 0 then return 1
  let some idx := target.getModuleIdx? mod
    | throw <| .userError s!"module {mod} not found"
  -- The certificates defined in the module.
  let certs := target.constants.map₁.fold (init := #[]) fun acc n _ =>
    if n.isStr && n.getString! == "_asm_verified" && target.getModuleIdxFor? n == some idx then
      acc.push n else acc
  let certs := certs.qsort (·.toString < ·.toString)
  let mut failures := 0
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
      unless t.type.getAppFn.constName? == some `AsmExternal.Certified do
        IO.eprintln s!"asm_extern_replay: `{c}` does not state `AsmExternal.Certified`"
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
    -- The toolchain's own modules are identified by the toolchain's version and commit; every
    -- other `.olean` part is hashed.
    let libDir ← IO.FS.realPath libDir
    let mut files := baseFiles
    for (m, f) in targetFiles do files := files.insert m f
    let mods := files.toArray.qsort (·.1.toString < ·.1.toString)
    let mut oleans := #[]
    let mut toolchainModules := 0
    for (m, f) in mods do
      let parts := f
      if parts.all (isWithin libDir ·) then
        toolchainModules := toolchainModules + 1
        continue
      let parts ← sha256 parts
      oleans := oleans.push <| Json.mkObj [("module", toJson m.toString),
        ("base", toJson (baseFiles.contains m)), ("target", toJson (targetFiles.contains m)),
        ("parts", toJson (parts.map fun (p, h) => Json.mkObj
          [("path", toJson p.toString), ("sha256", toJson h)]))]
    let toolchain := Json.mkObj [("version", toJson Lean.versionString),
      ("githash", toJson Lean.githash), ("sysroot", toJson sysroot.toString),
      ("libDir", toJson libDir.toString),
      ("modules", toJson toolchainModules)]
    let certJson := certs.map fun c => Json.mkObj [("name", toJson c.toString),
      ("typeHash", toJson (toString ((target.find? c).map (·.type.hash)).get!))]
    let record := Json.mkObj [("schema", "asm_extern.replay"), ("version", 2),
      ("module", toJson mod.toString), ("pinned", toJson (pinnedModules.map (·.toString))),
      ("certificates", toJson certJson), ("toolchain", toolchain), ("oleans", toJson oleans)]
    if let some dir := file.parent then IO.FS.createDirAll dir
    IO.FS.writeFile file (record.pretty ++ "\n")
  return 0

end AsmExternal.Replay

open AsmExternal.Replay in
unsafe def main (args : List String) : IO UInt32 := do
  match parseArgs args {} with
  | .error e => IO.eprintln s!"{e}\n{usage}"; return 2
  | .ok { module := none, .. } => IO.eprintln usage; return 2
  | .ok opts@{ module := some mod, .. } =>
    try run opts mod
    catch e =>
      IO.eprintln s!"asm_extern_replay: {mod}: {e}"
      return 1
