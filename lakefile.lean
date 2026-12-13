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

/-- The certificate reader of `docs/soundness.md` §8.2–8.3:
`asm_extern_read <request.json> <out-dir>`, run once per library by the `asm_extern.read` facet. -/
lean_exe asm_extern_read where
  root := `AsmExternalTools.Read

/-!
## The `asm_extern.read` library facet and the `asm_extern.o` module facet

`@[asm_extern]` stores, for each routine, a certificate `foo._asm_verified` and a manifest
`foo._asm_manifest` in the module (`docs/soundness.md` §8). For a library, `asm_extern.read`:
1. checks the supported configuration (§3.4), before reading anything: the C backend; the C
   compiler (the toolchain's, `LEAN_CC` unset) targets `x86_64-*-linux-gnu`, and a probe compiled
   with the library's flags is LP64 x86-64 Linux; `moreLeancArgs` within an exact allowlist;
   `weakLeancArgs`, `moreLinkArgs` and `weakLinkArgs` empty, on the package, the library and the
   package's executables;
2. runs the reader `asm_extern_read` on the exact `.olean` parts of every module of the library
   (selected by each module's format, from one build result, with their digests). The reader
   checks the correspondence of registrations, certificates and manifests, the certificates'
   types and axioms, the prototypes and the final signatures, and writes the inventory and, per
   module, the routine records with their expected-object records (the certified literals).

For a module, `asm_extern.o` then, for each routine: checks that its `include_asm` inputs have not
changed (in the trace, so also on a cache hit); writes `S.s` from the recorded source and assembles
it with GNU `as` (no preprocessor); runs the object check `asm_extern_objcheck` on the certified
literal, which writes the evidence; and checks the C prototype in the module's C file (§10,
part 3). It links the objects with `ld -r` and records which member carries each `.text.S`.

To use it from another package, declare the facet's type and add it to the library's native facets:
```
module_data asm_extern.o : FilePath

lean_lib MyLib where
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]
```
Executables then link the assembly of every module they import. The interpreter (`#eval`) cannot
call these functions unless the module is loaded as native code. Only x86-64 Linux (ELF) is
supported.
-/

/-- The options allowed in `moreLeancArgs` (§3.4). Everything else is an error. -/
def leancAllowlist : Array String :=
  #["-O0", "-O1", "-O2", "-O3", "-Os", "-g", "-g0", "-fomit-frame-pointer",
    "-fno-omit-frame-pointer"]

/-- The configuration probe: compiled with the library's C flags, it fails unless the target is
LP64 x86-64 Linux. -/
def probeSource : String :=
  "_Static_assert(sizeof(void*) == 8, \"asm_extern: pointers must be 64 bits\");\n\
   _Static_assert(sizeof(__SIZE_TYPE__) == 8, \"asm_extern: size_t must be 64 bits\");\n\
   #if !defined(__x86_64__) || !defined(__linux__) || defined(_WIN32)\n\
   #error \"asm_extern: the target must be x86-64 Linux\"\n\
   #endif\n"

/-- Run a command and return its standard output, failing the job with `what` otherwise. -/
def runOut (cmd : String) (args : Array String) : JobM String := do
  let out ← IO.Process.output { cmd, args } |>.toBaseIO
  match out with
  | .ok o =>
    unless o.exitCode == 0 do error s!"asm_extern: `{cmd} {" ".intercalate args.toList}` failed:\n{o.stderr}"
    return o.stdout
  | .error e => error s!"asm_extern: could not run `{cmd}`: {e}"

/-- SHA-256 of a file, by `sha256sum`. -/
def sha256File (f : FilePath) : JobM String := do
  return ((← runOut "sha256sum" #[f.toString]).splitOn " ").headD ""

/-- The supported configuration of `docs/soundness.md` §3.4, for `lib`. Returns a description of
the configuration and of the tools, for the trace. -/
def checkConfig (lib : LeanLib) : JobM String := do
  let pkg := lib.pkg
  if lib.backend matches .llvm then
    error "asm_extern: the LLVM backend is not supported (C backend only)"
  let lean ← getLeanInstall
  -- The target of the C compiler that builds the module's C (`LEAN_CC` if set).
  let machine := (← runOut lean.cc.toString #["-dumpmachine"]).trimAscii.toString
  unless machine.startsWith "x86_64-" && machine.endsWith "-linux-gnu" do
    error s!"asm_extern: target `{machine}` is not supported (x86-64 Linux LP64 SysV, C backend only)"
  if (← IO.getEnv "LEAN_CC").isSome || lean.customCc then
    error s!"asm_extern: `LEAN_CC` must be unset (the C compiler must be the toolchain's own; \
      it is `{lean.cc}`)"
  let sources : Array (String × Lean.Name × Array String × Array String × Array String × Array String) :=
    #[("package", pkg.baseName, pkg.moreLeancArgs, pkg.weakLeancArgs, pkg.moreLinkArgs,
        pkg.weakLinkArgs),
      ("library", lib.name, lib.config.moreLeancArgs, lib.config.weakLeancArgs,
        lib.config.moreLinkArgs, lib.config.weakLinkArgs)] ++
    pkg.leanExes.map fun exe =>
      ("executable", exe.name, #[], #[], exe.config.moreLinkArgs, exe.config.weakLinkArgs)
  for (kind, name, more, weak, link, weakLink) in sources do
    for a in more do
      unless leancAllowlist.contains a do
        error s!"asm_extern: C compiler option `{a}` is not allowed ({kind} `{name}` has it in \
          `moreLeancArgs`; allowed: {" ".intercalate leancAllowlist.toList})"
    unless weak.isEmpty do
      error s!"asm_extern: `weakLeancArgs` must be empty ({kind} `{name}` has \
        `{" ".intercalate weak.toList}`)"
    unless link.isEmpty do
      error s!"asm_extern: `moreLinkArgs` must be empty ({kind} `{name}` has \
        `{" ".intercalate link.toList}`)"
    unless weakLink.isEmpty do
      error s!"asm_extern: `weakLinkArgs` must be empty ({kind} `{name}` has \
        `{" ".intercalate weakLink.toList}`)"
  -- `leancArgs` is then exactly Lake's default for the build type, plus allowlisted options.
  -- The probe, compiled as Lake compiles the module's C (plus `-DLEAN_EXPORTING` for exports).
  let dir := pkg.buildDir / "asm_extern" / "lib" / lib.name.toString
  IO.FS.createDirAll dir
  let probe := dir / "probe.c"
  IO.FS.writeFile probe probeSource
  let args := #["-c", "-o", (dir / "probe.o").toString, probe.toString, "-I",
    lean.includeDir.toString] ++ lean.ccFlags ++ lib.weakLeancArgs ++ lib.leancArgs
  let _ ← runOut lean.cc.toString args
  -- The tools, by path and version.
  let mut tools := #[]
  for t in ["as", "ld", "llvm-objdump", "llvm-readobj"] do
    let path := (← runOut "sh" #["-c", s!"command -v {t}"]).trimAscii.toString
    let version := ((← runOut t #["--version"]).splitOn "\n").filter (· ≠ "") |>.take 2
    tools := tools.push s!"{t}={path} ({" / ".intercalate version})"
  return s!"backend={lib.backend} cc={lean.cc} machine={machine} \
    leancArgs={lib.leancArgs} weakLeancArgs={lib.weakLeancArgs} tools={tools}"

/-- The directory of the reader's output for `lib`. -/
def readDir (lib : LeanLib) : FilePath := lib.pkg.buildDir / "asm_extern" / "lib" / lib.name.toString

library_facet asm_extern.read (lib : LeanLib) : FilePath := do
  let ws ← getWorkspace
  let some reader := ws.findLeanExe? `asm_extern_read
    | error "asm_extern: the `asm_extern_read` executable is not in the workspace"
  let readerJob ← reader.exe.fetch
  let mods ← (← lib.modules.fetch).await
  let mut artJobs := #[]
  for m in mods do
    artJobs := artJobs.push <| (← m.elabArts.fetch).map (sync := true) (m, ·)
  let dir := readDir lib
  let out := dir / "inventory.json"
  let dep := readerJob.zipWith (·, ·) (Job.collectArray artJobs)
  buildFileAfterDep out dep (extraDepTrace := do
      let config ← checkConfig lib
      return .ofHash (Hash.ofString config) s!"asm_extern configuration: {config}")
    fun (exe, arts) => do
      -- The exact parts of each module's build result, by its format (§8.2).
      let mut modules := #[]
      for (m, a) in arts do
        let mut parts : Array (String × Artifact) := #[("olean", a.olean)]
        if a.isModule then
          let some s := a.oleanServer?
            | error s!"asm_extern: module `{m.name}` is a `module`, but its build result has no \
                `.olean.server` part"
          let some p := a.oleanPrivate?
            | error s!"asm_extern: module `{m.name}` is a `module`, but its build result has no \
                `.olean.private` part"
          parts := parts ++ #[("olean.server", s), ("olean.private", p)]
        let mut ps := #[]
        for (kind, art) in parts do
          unless ← art.path.pathExists do
            error s!"asm_extern: module `{m.name}`: the part `.{kind}` ({art.path}) is missing"
          unless (← computeBinFileHash art.path) == art.hash do
            error s!"asm_extern: module `{m.name}`: the part `.{kind}` ({art.path}) differs from \
              its build result"
          ps := ps.push <| Lean.Json.mkObj [("kind", kind), ("path", art.path.toString),
            ("sha256", ← sha256File art.path)]
        let name := Lean.Json.arr <| m.name.componentsRev.reverse.toArray.map fun
          | .str _ s => Lean.Json.str s
          | .num _ k => Lean.Json.mkObj [("num", toString k)]
          | .anonymous => Lean.Json.null
        modules := modules.push <| Lean.Json.mkObj [("module", name),
          ("isModule", a.isModule), ("parts", Lean.Json.arr ps)]
      let req := Lean.Json.mkObj [("schema", "asm_extern.read-request"),
        ("library", lib.name.toString), ("modules", Lean.Json.arr modules)]
      IO.FS.createDirAll dir
      if ← (dir / "modules").pathExists then IO.FS.removeDirAll (dir / "modules")
      IO.FS.writeFile (dir / "request.json") (req.pretty ++ "\n")
      proc { cmd := exe.toString, args := #[(dir / "request.json").toString, dir.toString],
             env := ← getAugmentedEnv } (quiet := true)

/-- A routine's record, as the reader writes it. -/
structure RoutineRecord where
  symbol : String
  expected : Lean.Json
  source : String
  cPrototype : String
  inputs : Array (Lean.Name × String × String)

def decodeName (j : Lean.Json) : Except String Lean.Name := do
  let cs ← j.getArr?
  cs.foldlM (init := .anonymous) fun acc c => do
    match c with
    | .str s => pure (.str acc s)
    | _ => pure (.num acc (← (← c.getObjValAs? String "num").toNat?.elim (.error "bad name") pure))

/-- The routine records of `mod`, from the reader's output. -/
def readRecords (mod : Module) : JobM (Array String × Array RoutineRecord) := do
  let file := readDir mod.lib / "modules" / s!"{mod.name}.json"
  unless ← file.pathExists do
    error s!"asm_extern: the reader wrote no records for `{mod.name}` ({file} is missing)"
  let text ← IO.FS.readFile file
  let parse : Except String (Array String × Array RoutineRecord) := do
    let j ← Lean.Json.parse text
    let flags ← j.getObjValAs? (Array String) "asFlags"
    let rs ← (← j.getObjVal? "routines").getArr?
    let rs ← rs.mapM fun r => do
      let inputs ← (← (← r.getObjVal? "inputs").getArr?).mapM fun i => do
        return (← decodeName (← i.getObjVal? "module"), ← i.getObjValAs? String "path",
          ← i.getObjValAs? String "sha256")
      return ({ symbol := ← r.getObjValAs? String "symbol", expected := ← r.getObjVal? "expected",
                source := ← r.getObjValAs? String "source",
                cPrototype := ← r.getObjValAs? String "cPrototype", inputs } : RoutineRecord)
    return (flags, rs)
  match parse with
  | .ok r => return r
  | .error e => error s!"asm_extern: cannot read the records of `{mod.name}` ({file}): {e}"

/-- Whether `line` declares the C function `sym` (a top-level `T S(…);` line). -/
def declaresSym (sym line : String) : Bool :=
  match line.splitOn s!" {sym}(" with
  | [ty, rest] =>
    let ty := ty.trimAscii.toString
    !ty.isEmpty && ty.all (fun c => c.isAlphanum || c == '_' || c == ' ' || c == '*') &&
      rest.trimAscii.toString.endsWith ");"
  | _ => false

module_facet asm_extern.o (mod : Module) : FilePath := do
  let ws ← getWorkspace
  let some objcheck := ws.findLeanExe? `asm_extern_objcheck
    | error "asm_extern: the `asm_extern_objcheck` executable is not in the workspace"
  let readJob ← (mod.lib.facet `asm_extern.read).fetch
  let checkJob ← objcheck.exe.fetch
  let cJob ← mod.c.fetch
  let dir := mod.pkg.buildDir / "asm_extern" / mod.name.toString
  let oFile := dir / "asm_extern.o"
  let dep := readJob.zipWith (·, ·) (checkJob.zipWith (·, ·) cJob)
  -- The `include_asm` guard (§11), computed before Lake decides whether `oFile` is up to date, so
  -- it also runs on a cache hit. It also traces the module's records and notes whether the facet's
  -- other outputs are present.
  let guard : JobM BuildTrace := do
    let (_, recs) ← readRecords mod
    -- The module's records themselves: the reader's output trace is only the inventory's hash,
    -- and a change of source or flags alone does not change the inventory.
    let mut digests := #[s!"records={← sha256File (readDir mod.lib / "modules" / s!"{mod.name}.json")}"]
    let mut present := ← (dir / "members.json").pathExists
    for r in recs do
      for (owner, path, recorded) in r.inputs do
        let some om := ws.findModule? owner
          | error s!"asm_extern: the `include_asm` input `{path}` of `{owner}` belongs to no \
              module of the workspace"
        let file := om.leanFile.parent.getD "." / path
        let now ← if ← file.pathExists then sha256File file else pure "(missing)"
        unless now == recorded do
          error s!"asm_extern: `{path}` changed since `{owner}` was elaborated (sha256 \
            {recorded} recorded, now {now}). Add the directory to the library's `needs` (see the \
            manual)."
        digests := digests.push s!"{file}={now}"
      present := present && (← (dir / s!"{r.symbol}.evidence.json").pathExists)
    return .ofHash (Hash.ofString s!"{digests} {present}") s!"asm_extern inputs: {digests}"
  buildFileAfterDep oFile dep (extraDepTrace := guard) fun (_, checker, cFile) => do
    let (flags, recs) ← readRecords mod
    if ← dir.pathExists then IO.FS.removeDirAll dir
    IO.FS.createDirAll dir
    -- Assembled by `as` itself, from `.s` files: no C preprocessor runs on the source.
    let assemble (o s : FilePath) :=
      proc { cmd := "as", args := flags ++ #["-o", o.toString, s.toString] }
    if recs.isEmpty then
      let sFile := dir / "empty.s"
      IO.FS.writeFile sFile ".section .note.GNU-stack,\"\",@progbits\n"
      assemble oFile sFile
      IO.FS.writeFile (dir / "members.json") "[]\n"
      return
    let cLines := (← IO.FS.readFile cFile).splitOn "\n"
    let mut objs := #[]
    let mut members := #[]
    for r in recs do
      let sym := r.symbol
      let sFile := dir / s!"{sym}.s"
      let o := dir / s!"{sym}.o"
      let expected := dir / s!"{sym}.expected.json"
      let evidence := dir / s!"{sym}.evidence.json"
      IO.FS.writeFile sFile r.source
      IO.FS.writeFile expected (r.expected.pretty ++ "\n")
      assemble o sFile
      -- The object check (§9.2) against the certified literal; it writes the evidence.
      proc { cmd := checker.toString,
             args := #["--evidence", evidence.toString, expected.toString, o.toString] }
        (quiet := true)
      -- The C prototype (§10, part 3).
      let decls := cLines.filter (declaresSym sym)
      match decls with
      | [line] =>
        unless line.trimAscii.toString == r.cPrototype do
          error s!"asm_extern: the C prototype of `{sym}` in {cFile.fileName.getD ""} is \
            `{line.trimAscii}`, but the manifest expects `{r.cPrototype}`"
      | [] => error s!"asm_extern: {cFile.fileName.getD ""} declares no C prototype for `{sym}`"
      | _ => error s!"asm_extern: {cFile.fileName.getD ""} declares `{sym}` more than once"
      objs := objs.push o.toString
      members := members.push <| Lean.Json.mkObj [("symbol", sym), ("section", s!".text.{sym}"),
        ("member", o.fileName.getD ""), ("sha256", ← sha256File o)]
    proc { cmd := "ld", args := #["-r", "-o", oFile.toString] ++ objs }
    -- Which member of the aggregate carries each routine's section (§8.3).
    IO.FS.writeFile (dir / "members.json") ((Lean.Json.arr members).pretty ++ "\n")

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

/-- The `include_asm` sources of the tests: a change to any of them rebuilds the test modules
(`docs/soundness.md` §11). -/
input_dir asm_test_sources where
  path := "tests/AsmExternalTests"
  filter := .extension (.mem #["s", "S"])

@[default_target] lean_lib AsmExternalTests where
  srcDir := "tests"
  globs := #[.submodules `AsmExternalTests]
  needs := #[asm_test_sources]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

@[default_target] lean_exe asm_extern_demo where
  srcDir := "tests"
  root := `AsmExternalTests.Main
