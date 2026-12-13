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
`foo._asm_manifest` in the module (`docs/soundness.md` §8). Both facets run on every build: they
cache no check result, so nothing left in `.lake` by an earlier build (or restored from an
artifact cache) is trusted. For a library, `asm_extern.read`:
1. checks the supported configuration (§3.4): no compiler-affecting environment variable
   (`LEAN_CC`, `CCC_OVERRIDE_OPTIONS`, …); the C backend; the toolchain's C compiler targets
   `x86_64-*-linux-gnu`, and a probe compiled with the library's flags is LP64 x86-64 Linux;
   `moreLeancArgs` within an exact allowlist; `weakLeancArgs`, `moreLinkArgs` and `weakLinkArgs`
   empty, on the library and every package, library and executable of its package and of the
   root package; no `bootstrap` package; GNU `as` and `ld`, and
   LLVM 15's `llvm-objdump` and `llvm-readobj`;
2. runs the reader `asm_extern_read` of the `asm_external` package (not any executable of that
   name elsewhere in the workspace) on the exact `.olean` parts of every module of the library
   and of every module they import outside the toolchain, selected by each module's format from
   one build result and checked against Lake's hashes. The reader checks the correspondence of
   registrations, certificates and manifests, the certificates' types and axioms, the
   prototypes, the inputs and the final signatures, and writes the inventory (with the
   configuration and the digest of each module's records) and, per module, the routine records
   with their expected-object records (the certified literals).

For a module, `asm_extern.o` then reads the inventory and the module's records once, requires
the records' digest to be the one in the inventory and their fields to be consistent, checks that
the `include_asm` inputs have not changed, and, for each routine: writes `S.s` from the recorded
source and assembles it with GNU `as` (no preprocessor); runs the object check
`asm_extern_objcheck` on the certified literal, which writes the evidence; checks the C
prototype in the module's C file (§10, part 3) against the one the reader derived from the final
signature. It links the objects with `ld -r`, after checking that each still has the digest of the
bytes that were checked, and runs the aggregate check, which writes the member record (the
aggregate's digest, and which member carries each `.text.S`). Its trace is the aggregate's digest,
the records' digest and the configuration.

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

/-- Environment variables that change what the C compiler or the linker does without appearing
in Lake's argument lists. The build fails if any is set. -/
def compilerEnvVars : Array String :=
  #["LEAN_CC", "CCC_OVERRIDE_OPTIONS", "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH",
    "OBJC_INCLUDE_PATH", "OBJCPLUS_INCLUDE_PATH", "COMPILER_PATH", "GCC_EXEC_PREFIX",
    "LIBRARY_PATH", "LEAN_AR"]

/-- The configuration probe: compiled with the library's C flags, it fails unless the target is
LP64 x86-64 Linux. -/
def probeSource : String :=
  "_Static_assert(sizeof(void*) == 8, \"asm_extern: pointers must be 64 bits\");\n\
   _Static_assert(sizeof(__SIZE_TYPE__) == 8, \"asm_extern: size_t must be 64 bits\");\n\
   #if !defined(__x86_64__) || !defined(__linux__) || defined(_WIN32)\n\
   #error \"asm_extern: the target must be x86-64 Linux\"\n\
   #endif\n"

/-- The source of a module's object when it has no routines (`AsmExternal.Emit.emptySource`, which
a lakefile cannot import): the stack note and the SHSTK property note of §9.5. -/
def emptySource : String :=
  "\t.section\t.note.GNU-stack,\"\",@progbits\n\
   \t.section\t.note.gnu.property,\"a\",@note\n\t.p2align\t3\n\
   \t.long\t4\n\t.long\t16\n\t.long\t5\n\t.asciz\t\"GNU\"\n\
   \t.long\t0xc0000002\n\t.long\t4\n\t.long\t2\n\t.p2align\t3\n"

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

/-- SHA-256 of bytes already read, by `sha256sum` on its standard input. -/
def sha256Bytes (b : ByteArray) : JobM String := do
  let child ← IO.Process.spawn { cmd := "sha256sum", stdin := .piped, stdout := .piped }
  let (stdin, child) ← child.takeStdin
  stdin.write b
  stdin.flush
  let _ := stdin
  let out ← IO.asTask child.stdout.readToEnd
  let code ← child.wait
  let out ← IO.ofExcept out.get
  unless code == 0 do error "asm_extern: sha256sum failed"
  return (out.splitOn " ").headD ""

/-- The `asm_external` package, which provides the facets and their executables: the package
whose directory is this lakefile's (`__dir__`). It is not found by name, because a root package may
itself be named `asm_external`, and Lake resolves that name to the root package. -/
def findAsmPackage (ws : Workspace) : IO Package := do
  let here ← IO.FS.realPath __dir__
  for pkg in ws.packages do
    if (← IO.FS.realPath pkg.dir) == here then return pkg
  throw <| IO.userError s!"asm_extern: no package of the workspace is in {here}, the directory \
    of the package that defines the `asm_extern` facets"

def asmPackage : FetchM Package := do
  let ws ← getWorkspace
  let pkg ← findAsmPackage ws
  -- Another package with this package's name would make every name-based lookup ambiguous (Lake
  -- resolves it to the root package), so it is rejected outright.
  for other in ws.packages do
    if other.baseName == pkg.baseName && (← IO.FS.realPath other.dir) != (← IO.FS.realPath pkg.dir) then
      error s!"asm_extern: the workspace has another package named `{pkg.baseName}` (in \
        {other.dir}); rename it, so that the package of the `asm_extern` facets is unambiguous"
  return pkg

/-- The executable `name` of the `asm_external` package. A target of the same name in another
package is never used. -/
def asmExe (name : Lean.Name) : FetchM LeanExe := do
  let pkg ← asmPackage
  let some exe := pkg.findLeanExe? name
    | error s!"asm_extern: the package `asm_external` has no executable `{name}`"
  return exe

/-- The supported configuration of `docs/soundness.md` §3.4, for `lib`. Returns a description of
the configuration and of the tools, for the traces. -/
def checkConfig (lib : LeanLib) : JobM String := do
  let pkg := lib.pkg
  if lib.backend matches .llvm then
    error "asm_extern: the LLVM backend is not supported (C backend only)"
  let lean ← getLeanInstall
  -- The target of the C compiler that builds the module's C.
  let machine := (← runOut lean.cc.toString #["-dumpmachine"]).trimAscii.toString
  unless machine.startsWith "x86_64-" && machine.endsWith "-linux-gnu" do
    error s!"asm_extern: target `{machine}` is not supported (x86-64 Linux LP64 SysV, C backend only)"
  -- The probe, compiled as Lake compiles the module's C (plus `-DLEAN_EXPORTING` for exports).
  let dir := pkg.buildDir / "asm_extern" / "lib" / lib.name.toString
  IO.FS.createDirAll dir
  let probe := dir / "probe.c"
  IO.FS.writeFile probe probeSource
  let args := #["-c", "-o", (dir / "probe.o").toString, probe.toString, "-I",
    lean.includeDir.toString] ++ lean.ccFlags ++ lib.weakLeancArgs ++ lib.leancArgs
  let out ← IO.Process.output { cmd := lean.cc.toString, args } |>.toBaseIO
  match out with
  | .ok o =>
    unless o.exitCode == 0 do
      error s!"asm_extern: the configuration probe (LP64 x86-64 Linux) fails with the C flags of \
        library `{lib.name}`:\n{o.stderr}"
  | .error e => error s!"asm_extern: could not run `{lean.cc}`: {e}"
  -- Then the environment, and the compiler: the target and the probe are checked first, so that
  -- each has a fixture of its own.
  let set ← compilerEnvVars.filterM fun v => return (← IO.getEnv v).isSome
  unless set.isEmpty do
    error s!"asm_extern: the environment variables {", ".intercalate (set.toList.map (s!"`{·}`"))} \
      must be unset (they change the C compiler's or the linker's behaviour outside Lake's \
      arguments; checked: {" ".intercalate compilerEnvVars.toList})"
  if lean.customCc then
    error s!"asm_extern: the C compiler must be the toolchain's own, but it is `{lean.cc}`"
  -- The include path of the module's C job: Lake passes `-I` with the toolchain's include
  -- directory, except for a `bootstrap` package, whose C is compiled against the headers in its
  -- own build directory (`Package.getLeanIncludeDir?`). The probe uses the toolchain's, so the two
  -- must agree. (No other Lake option changes that include path; `-I` in `moreLeancArgs` is not in
  -- the allowlist, and `weakLeancArgs` must be empty.)
  if pkg.bootstrap then
    error s!"asm_extern: package `{pkg.baseName}` sets `bootstrap := true`, so Lake compiles its C \
      against the headers in `{pkg.bootstrapIncludeDir}` rather than the toolchain's \
      (`{lean.includeDir}`)"
  -- The options of the library, then of its package (the package itself, every library and every
  -- executable), then of the root package if that is another one. A sibling library's flags reach
  -- objects linked with the routine (a `-D` can rename the symbol in its callers), so they are
  -- checked too. The other packages of the workspace are the image check's (PR 1f).
  let ofLib (l : LeanLib) := ("library", l.name, l.config.moreLeancArgs, l.config.weakLeancArgs,
    l.config.moreLinkArgs, l.config.weakLinkArgs)
  let ofPkg (p : Package) :=
    #[("package", p.baseName, p.moreLeancArgs, p.weakLeancArgs, p.moreLinkArgs,
        p.weakLinkArgs)] ++
    (p.leanLibs.filter (fun l => !(p == pkg && l.name == lib.name))).map ofLib ++
    p.leanExes.map fun exe =>
      ("executable", exe.name, exe.config.moreLeancArgs, exe.config.weakLeancArgs,
        exe.config.moreLinkArgs, exe.config.weakLinkArgs)
  let root := (← getWorkspace).root
  let sources : Array (String × Lean.Name × Array String × Array String × Array String × Array String) :=
    #[ofLib lib] ++ ofPkg pkg ++ (if root == pkg then #[] else ofPkg root)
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
  -- The tools, by path and version: GNU `as` and `ld`, LLVM 15's `llvm-objdump` and
  -- `llvm-readobj`.
  let mut tools := #[]
  for (t, expect) in [("as", "GNU assembler"), ("ld", "GNU ld"),
      ("llvm-objdump", "LLVM version 15."), ("llvm-readobj", "LLVM version 15.")] do
    let path := (← runOut "sh" #["-c", s!"command -v {t}"]).trimAscii.toString
    let lines := ((← runOut t #["--version"]).splitOn "\n").filter (· ≠ "")
    unless lines.take 2 |>.any (·.contains expect) do
      error s!"asm_extern: `{t}` ({path}) is not supported: it reports \
        `{lines.headD ""}`, but the build requires {if t.startsWith "llvm" then
          s!"LLVM 15's `{t}`" else if t == "as" then "GNU as" else "GNU ld"}"
    tools := tools.push s!"{t}={path} ({" / ".intercalate (lines.take 2)})"
  return s!"backend={lib.backend} cc={lean.cc} machine={machine} \
    leancArgs={lib.leancArgs} weakLeancArgs={lib.weakLeancArgs} tools={tools}"

/-- The directory of the reader's output for `lib`. -/
def readDir (lib : LeanLib) : FilePath := lib.pkg.buildDir / "asm_extern" / "lib" / lib.name.toString

/-- The name, as the manifest encodes it: an array of components. -/
def encodeName (n : Lean.Name) : Lean.Json :=
  Lean.Json.arr <| n.componentsRev.reverse.toArray.map fun
    | .str _ s => Lean.Json.str s
    | .num _ k => Lean.Json.mkObj [("num", toString k)]
    | .anonymous => Lean.Json.null

/-- The parts of a module's build result that the reader imports, checked against Lake's hashes
for that result. (The reader records their SHA-256 digests in the inventory.) -/
def partsOf (m : Module) (a : ModuleOutputArtifacts) : JobM (Array Lean.Json) := do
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
    ps := ps.push <| Lean.Json.mkObj [("kind", kind), ("path", art.path.toString)]
  return ps

library_facet asm_extern.read (lib : LeanLib) : FilePath := do
  let readerJob ← (← asmExe `asm_extern_read).exe.fetch
  let mods ← (← lib.modules.fetch).await
  -- The library's modules, and every workspace module they import (the toolchain's are found by
  -- the reader in the toolchain's own directory).
  let mut all : Array (Module × Bool) := #[]
  let mut seen : Lean.NameSet := {}
  for m in mods do
    unless seen.contains m.name do
      seen := seen.insert m.name
      all := all.push (m, true)
  for m in mods do
    for d in (← (← m.transImports.fetch).await) do
      unless seen.contains d.name do
        seen := seen.insert d.name
        all := all.push (d, false)
  let mut artJobs := #[]
  for (m, audit) in all do
    artJobs := artJobs.push <| (← m.elabArts.fetch).map (sync := true) (m, audit, ·)
  let dir := readDir lib
  let out := dir / "inventory.json"
  let sysroot := (← getLeanInstall).sysroot
  let dep := readerJob.zipWith (·, ·) (Job.collectArray artJobs)
  -- No up-to-date check: the configuration is checked, and the reader run, on every build.
  dep.mapM fun (exe, arts) => do
    let config ← checkConfig lib
    let mut modules := #[]
    for (m, audit, a) in arts do
      modules := modules.push <| Lean.Json.mkObj [("module", encodeName m.name),
        ("isModule", a.isModule), ("audit", audit), ("parts", Lean.Json.arr (← partsOf m a))]
    let req := Lean.Json.mkObj [("schema", "asm_extern.read-request"), ("version", (2 : Nat)),
      ("library", lib.name.toString), ("sysroot", sysroot.toString), ("configuration", config),
      ("modules", Lean.Json.arr modules)]
    IO.FS.createDirAll dir
    for f in [dir / "modules", out] do
      if ← f.isDir then IO.FS.removeDirAll f else if ← f.pathExists then IO.FS.removeFile f
    IO.FS.writeFile (dir / "request.json") (req.pretty ++ "\n")
    proc { cmd := exe.toString, args := #[(dir / "request.json").toString, dir.toString] }
      (quiet := true)
    setTrace (.ofHash (Hash.ofString (← IO.FS.readFile out)) s!"asm_extern inventory of {lib.name}")
    return out

/-- A routine's record, as the reader writes it. -/
structure RoutineRecord where
  decl : Lean.Name
  symbol : String
  certificate : Lean.Name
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

/-- A module's records, decoded from the bytes `bytes` (read once) and checked against the
inventory `inv`: the digest the inventory lists for the module, the schema and version, the module,
and for each routine its certificate and symbol, which must be the inventory's. -/
def checkRecords (mod : Module) (inv : Lean.Json) (bytes : ByteArray) :
    JobM (String × Array String × Array RoutineRecord) := do
  let digest ← sha256Bytes bytes
  let some text := String.fromUTF8? bytes
    | error s!"asm_extern: the records of `{mod.name}` are not UTF-8"
  let parse : Except String (Array String × Array RoutineRecord) := do
    -- The inventory's entry for this module.
    unless (← inv.getObjValAs? String "schema") == "asm_extern.inventory" &&
        (← inv.getObjValAs? Nat "version") == 2 do throw "the inventory is not version 2"
    let entries ← (← inv.getObjVal? "records").getArr?
    let mine ← entries.filterM fun e => return (← decodeName (← e.getObjVal? "module")) == mod.name
    let #[entry] := mine | throw "the inventory does not list the module exactly once"
    unless (← entry.getObjValAs? String "sha256") == digest do
      throw s!"their SHA-256 is {digest}, but the inventory lists {← entry.getObjValAs? String "sha256"}"
    let j ← Lean.Json.parse text
    unless (← j.getObjValAs? String "schema") == "asm_extern.module-records" &&
        (← j.getObjValAs? Nat "version") == 1 do throw "they are not module records, version 1"
    unless (← decodeName (← j.getObjVal? "module")) == mod.name do throw "they are another module's"
    let flags ← j.getObjValAs? (Array String) "asFlags"
    let rs ← (← j.getObjVal? "routines").getArr?
    let rs ← rs.mapM fun r => do
      let inputs ← (← (← r.getObjVal? "inputs").getArr?).mapM fun i => do
        return (← decodeName (← i.getObjVal? "module"), ← i.getObjValAs? String "path",
          ← i.getObjValAs? String "sha256")
      let decl ← decodeName (← r.getObjVal? "decl")
      let symbol ← r.getObjValAs? String "symbol"
      let certificate ← decodeName (← r.getObjVal? "certificate")
      let expected ← r.getObjVal? "expected"
      unless certificate == decl ++ `_asm_verified do throw s!"`{decl}` has another certificate"
      unless symbol == decl.mangle "asm_extern_" do throw s!"`{decl}` has another symbol"
      unless (← expected.getObjValAs? String "symbol") == symbol do
        throw s!"the expected object of `{decl}` is for another symbol"
      return ({ decl, symbol, certificate, expected, inputs,
                source := ← r.getObjValAs? String "source",
                cPrototype := ← r.getObjValAs? String "cPrototype" } : RoutineRecord)
    -- Exactly the inventory's routines for this module.
    let invRs ← (← (← inv.getObjVal? "routines").getArr?).filterM fun e =>
      return (← decodeName (← e.getObjVal? "module")) == mod.name
    let key (d : Lean.Name) (s : String) (c : Lean.Name) := s!"{d} {s} {c}"
    let invKeys ← invRs.mapM fun e => do
      return key (← decodeName (← e.getObjVal? "decl")) (← e.getObjValAs? String "symbol")
        (← decodeName (← e.getObjVal? "certificate"))
    unless invKeys == rs.map (fun r => key r.decl r.symbol r.certificate) do
      throw "their routines are not the inventory's"
    return (flags, rs)
  match parse with
  | .ok (flags, rs) => return (digest, flags, rs)
  | .error e => error s!"asm_extern: the records of `{mod.name}` do not match the reader's \
      inventory: {e}"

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
  let readJob ← (mod.lib.facet `asm_extern.read).fetch
  let checkJob ← (← asmExe `asm_extern_objcheck).exe.fetch
  let artsJob ← mod.elabArts.fetch
  let dir := mod.pkg.buildDir / "asm_extern" / mod.name.toString
  let oFile := dir / "asm_extern.o"
  let dep := readJob.zipWith (·, ·) (checkJob.zipWith (·, ·) artsJob)
  -- No up-to-date check: everything below runs on every build, from the reader's fresh output.
  dep.mapM fun (invFile, checker, arts) => do
    -- The inventory and this module's records, each read once.
    let inv ← match Lean.Json.parse (← IO.FS.readFile invFile) with
      | .ok j => pure j
      | .error e => error s!"asm_extern: cannot read the inventory {invFile}: {e}"
    let config := (inv.getObjValAs? String "configuration").toOption.getD ""
    let recFile := readDir mod.lib / "modules" / s!"{mod.name}.json"
    let recBytes ← try IO.FS.readBinFile recFile catch _ =>
      error s!"asm_extern: the reader wrote no records for `{mod.name}` ({recFile} is missing)"
    let (digest, flags, recs) ← checkRecords mod inv recBytes
    -- The `include_asm` guard (§11).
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
    -- The module's C file, from the same build result as the parts the reader checked.
    let some cArt := arts.c?
      | error s!"asm_extern: the build result of `{mod.name}` has no C file"
    let cBytes ← IO.FS.readBinFile cArt.path
    unless Hash.ofByteArray cBytes == cArt.hash do
      error s!"asm_extern: the C file of `{mod.name}` ({cArt.path}) differs from its build result"
    let some cText := String.fromUTF8? cBytes
      | error s!"asm_extern: the C file of `{mod.name}` is not UTF-8"
    let cName := cArt.path.fileName.getD ""
    let cLines := cText.splitOn "\n"
    if ← dir.pathExists then IO.FS.removeDirAll dir
    IO.FS.createDirAll dir
    -- Assembled by `as` itself, from `.s` files: no C preprocessor runs on the source.
    let assemble (o s : FilePath) :=
      proc { cmd := "as", args := flags ++ #["-o", o.toString, s.toString] }
    let aggregate (evidence : Array String) := do
      proc { cmd := checker.toString,
             args := #["--aggregate", (dir / "members.json").toString, oFile.toString] ++ evidence }
        (quiet := true)
      let aggHash ← sha256File oFile
      setTrace (.ofHash (Hash.ofString s!"{aggHash} {digest} {config}")
        s!"asm_extern object {aggHash}, records {digest}")
      return oFile
    if recs.isEmpty then
      let sFile := dir / "empty.s"
      -- `AsmExternal.Emit.emptySource`: the stack note and the SHSTK note (§9.5), so that the
      -- empty object does not clear the SHSTK property of a link. The aggregate check requires it.
      IO.FS.writeFile sFile emptySource
      assemble oFile sFile
      return ← aggregate #[]
    let mut objs := #[]
    let mut evidence := #[]
    for r in recs do
      let sym := r.symbol
      let sFile := dir / s!"{sym}.s"
      let o := dir / s!"{sym}.o"
      let expected := dir / s!"{sym}.expected.json"
      let ev := dir / s!"{sym}.evidence.json"
      IO.FS.writeFile sFile r.source
      IO.FS.writeFile expected (r.expected.pretty ++ "\n")
      assemble o sFile
      -- The object check (§9.2) against the certified literal; it writes the evidence.
      proc { cmd := checker.toString,
             args := #["--evidence", ev.toString, expected.toString, o.toString] }
        (quiet := true)
      -- The evidence is of exactly the bytes about to be linked.
      let checked := match Lean.Json.parse (← IO.FS.readFile ev) with
        | .ok j => (j.getObjValAs? String "objectSha256").toOption
        | .error _ => none
      unless checked == some (← sha256File o) do
        error s!"asm_extern: `{o}` is not the object that the object check accepted"
      -- The C prototype (§10, part 3), as derived by the reader from the final signature.
      let decls := cLines.filter (declaresSym sym)
      match decls with
      | [line] =>
        unless line.trimAscii.toString == r.cPrototype do
          error s!"asm_extern: the C prototype of `{sym}` in {cName} is \
            `{line.trimAscii}`, but its final signature gives `{r.cPrototype}`"
      | [] => error s!"asm_extern: {cName} declares no C prototype for `{sym}`"
      | _ => error s!"asm_extern: {cName} declares `{sym}` more than once"
      objs := objs.push o.toString
      evidence := evidence.push ev.toString
    proc { cmd := "ld", args := #["-r", "-o", oFile.toString] ++ objs }
    -- The aggregate holds exactly the checked routines; this writes the member record.
    aggregate evidence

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
  let pkg ← findAsmPackage ws
  let some exe := pkg.findLeanExe? `asm_extern_replay_exe
    | error "asm_extern_replay: the package `asm_external` has no `asm_extern_replay` executable"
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
  let some kraken := ws.findPackageByName? `Kraken
    | error "asm_extern_replay: the package `Kraken` is not in the workspace"
  for p in [kraken, pkg] do
    base := base ++ #["--base", p.leanLibDir.toString]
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
