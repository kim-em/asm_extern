/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake
open Lake DSL System

package asm_external where
  testDriver := "asm_extern_demo"
  leanOptions := #[⟨`warningAsError, true⟩]

-- TRACKING: AeneasVerif/kraken#359; switch to AeneasVerif main once merged (see DEPENDENCIES.md)
require Kraken from git "https://github.com/kim-em/kraken" @ "75260379d082e8ceb7d87a13bfc7427e9c615609"

@[default_target] lean_lib AsmExternal

/-- The object check of `docs/soundness.md` §9.2: `asm_extern_objcheck <expected.json> <S.o>`. -/
@[default_target] lean_exe asm_extern_objcheck where
  root := `AsmExternal.ObjCheck.Main

/-!
## The `asm_extern.o` module facet

`@[asm_extern]` records `(symbol, assembler source)` pairs in the env extension
`AsmExternal.asmExternExt`. This facet reads them from a module's `.olean`, assembles each one, and
combines them into one relocatable object (one source per declaration, so local labels of different
programs never clash).

To use it from another package, declare the facet's type and add it to the library's native facets:
```
module_data asm_extern.o : FilePath

lean_lib MyLib where
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]
```
Executables then link the assembly of every module they import. The interpreter (`#eval`) cannot
call these functions unless the module is loaded as native code.

Only x86-64 ELF targets are supported (the sources use `.type` and `.note.GNU-stack`).
-/

/-- Must match `AsmExternal.Entry` and the name of `AsmExternal.asmExternExt`. The `.olean`'s
compacted region is deliberately never freed, since the returned strings live in it. -/
private unsafe def readAsmEntriesImpl (olean : FilePath) : IO (Array (String × String)) := do
  let (data, _region) ← Lean.readModuleData olean
  return match data.entries.find? (·.1 == `AsmExternal.asmExternExt) with
    | some (_, es) => es.map (unsafeCast · : _ → String × String)
    | none => #[]

@[implemented_by readAsmEntriesImpl]
private opaque readAsmEntries (olean : FilePath) : IO (Array (String × String))

module_facet asm_extern.o (mod : Module) : FilePath := do
  let dir := mod.pkg.buildDir / "asm_extern" / mod.name.toString
  let oFile := dir / "asm_extern.o"
  buildFileAfterDep oFile (← mod.olean.fetch) fun olean => do
    let entries ← readAsmEntries olean
    IO.FS.createDirAll dir
    -- Assembled by `as` itself, from `.s` files: no C preprocessor runs on the source.
    let assemble (o s : FilePath) (flags : Array String := #[]) :=
      proc { cmd := "as", args := flags ++ #["-o", o.toString, s.toString] }
    if entries.isEmpty then
      let sFile := dir / "empty.s"
      IO.FS.writeFile sFile ".section .note.GNU-stack,\"\",@progbits\n"
      assemble oFile sFile
    else
      unless System.Platform.target.startsWith "x86_64" && System.Platform.target.contains "linux" do
        error s!"asm_extern: {mod.name} has x86-64 assembly, but the target is {System.Platform.target}"
      let mut objs := #[]
      for (sym, src) in entries do
        let sFile := dir / s!"{sym}.s"
        IO.FS.writeFile sFile src
        let o := dir / s!"{sym}.o"
        assemble o sFile #["--64"]
        objs := objs.push o.toString
      proc { cmd := "ld", args := #["-r", "-o", oFile.toString] ++ objs }

/-! ## Logical replay

`lake run asm_extern_replay [MODULE…]` re-runs kernel type checking on the dependency closure of
every theorem named `…._asm_verified` in the given modules, against the pinned trusted modules
(`Init`, `Std`, `Lean`, `Kraken`, `AsmExternal`), one process per module. The pinned modules are
loaded from the toolchain and the build directories of the `Kraken` and `asm_external` packages,
not through `LEAN_PATH`. Without arguments, it checks every module of the root package that has
been built, except those under `AsmExternal`, so run it after `lake build`. Each module's replay
record is written to `.lake/build/asm_extern/replay/<module>.json`. See
`AsmExternalTools/Replay.lean`.
-/

/-- The replay executable, `asm_extern_replay MODULE`, run by the script of the same name. -/
lean_exe asm_extern_replay_exe where
  exeName := "asm_extern_replay"
  root := `AsmExternalTools.Replay

/-- Replay the certificates of the given modules (default: every built module of the root
package) against the pinned modules, one process per module. -/
script asm_extern_replay (args) do
  let ws ← getWorkspace
  let some exe := ws.findLeanExe? `asm_extern_replay_exe
    | error "asm_extern_replay: the `asm_extern_replay` executable is not in the workspace"
  let mods ← if args.isEmpty then do
      -- Every module of the root package that has been built (other than `AsmExternal` itself).
      let dir := ws.root.leanLibDir
      let files ← if ← dir.pathExists then dir.walkDir else pure #[]
      let mut mods := #[]
      for f in files do
        unless f.extension == some "olean" do continue
        let some rel := (f.withExtension "").toString.dropPrefix? (dir.toString ++ "/") | continue
        let m := (rel.toString.splitOn "/").foldl Lean.Name.str .anonymous
        if (`AsmExternal).isPrefixOf m then continue
        let some mod := ws.findModule? m | continue
        unless mod.pkg.baseName == ws.root.baseName && (← mod.leanFile.pathExists) do continue
        mods := mods.push m
      pure (mods.qsort (·.toString < ·.toString))
    else pure (args.map String.toName).toArray
  let mut targets := #[]
  for m in mods ++ #[`Kraken, `AsmExternal] do
    let some mod := ws.findModule? m | error s!"asm_extern_replay: unknown module `{m}`"
    targets := targets.push mod
  let exeFile ← runBuild (cfg := { verbosity := .quiet }) do
    let exeJob ← exe.fetch
    let artJobs ← targets.mapM (·.elabArts.fetch)
    return exeJob.mix (Job.mixArray artJobs) |>.map fun _ => exe.file
  -- The pinned modules are loaded from these locations only, not through `LEAN_PATH`.
  let mut base := #[]
  for p in [`Kraken, `asm_external] do
    let some pkg := ws.findPackageByName? p
      | error s!"asm_extern_replay: the package `{p}` is not in the workspace"
    base := base ++ #["--base", pkg.leanLibDir.toString]
  let sysroot := ws.lakeEnv.lean.sysroot
  let env ← getAugmentedEnv
  let mut failed := #[]
  for m in mods do
    let record := ws.root.buildDir / "asm_extern" / "replay" / s!"{m}.json"
    let args := #["--sysroot", sysroot.toString] ++ base ++
      #["--record", record.toString, m.toString]
    let out ← IO.Process.output { cmd := exeFile.toString, args, env }
    IO.print out.stdout
    IO.eprint out.stderr
    unless out.exitCode == 0 do failed := failed.push m
  if failed.isEmpty then
    IO.println s!"asm_extern_replay: {mods.size} module(s) replayed"
    return 0
  IO.eprintln s!"asm_extern_replay: replay failed for {failed.toList}"
  return 1

/-! ## Tests: proved examples, `#guard_msgs` rejection tests, and an executable that runs them -/

@[default_target] lean_lib AsmExternalTests where
  srcDir := "tests"
  globs := #[.submodules `AsmExternalTests]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

@[default_target] lean_exe asm_extern_demo where
  srcDir := "tests"
  root := `AsmExternalTests.Main
