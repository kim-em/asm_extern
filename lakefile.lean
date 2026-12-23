/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lake
open Lake DSL System

package asm_extern where
  testDriver := "asm_extern_demo"
  leanOptions := #[⟨`warningAsError, true⟩]

-- The pin is `kim-em/kraken` `asm-external/combined`, on Lean v4.38.0-rc1: #363 (SSE scalar)
-- with #380 (`kstep` on spec lemmas that leave premises open), #360 (immediate shift counts) and
-- fork-only commits of ours (see DEPENDENCIES.md); switch to AeneasVerif main once all are merged.
-- TRACKING: AeneasVerif/kraken#360
-- TRACKING: AeneasVerif/kraken#363
-- TRACKING: AeneasVerif/kraken#380
require Kraken from git "https://github.com/kim-em/kraken" @ "c14249854a62efbb8bd149cf5e38c17c8aeee07d"


-- The shared model of Lean objects (`ValueAt`, `EncodesView`, `IsByteArray`, …) that the specs of
-- object arguments are stated in: `kim-em/lean-object-model` `main`, library `LeanObjectModel`
-- (see DEPENDENCIES.md).
require lean_object_model from git "https://github.com/kim-em/lean-object-model" @
  "a0d0ca0a785307b3b787a181ef4dd2a0e674882d"

-- The native facets of `AsmExtern`'s modules: Lake's C object, returned by a facet that also
-- diagnoses a library that omits `asm_extern.o` (see "The missing-facet diagnosis" below).
module_data asm_extern.facetcheck : FilePath
module_data asm_extern.facetcheck.export : FilePath

/-- The flag object (`AsmExtern.CpuFlags`), in hexadecimal: a copy of
`AsmExtern.CpuFlags.objectHex`, which the image check compares the linked object with (this
lakefile cannot import the library, and the object checker, which links it, cannot write it). -/
def cpuFlagsHex : String :=
  "7f454c4602010100000000000000000001003e0001000000000000000000000000000000000000008802000000000000" ++
  "0000000040000000000040000e000d005331c00fa283f807722db80700000031c90fa289d8c1e80883e00189dac1ea13" ++
  "83e20188050000000088150000000021d08805000000005bc30000000000000000000000000000000400000010000000" ++
  "05000000474e5500020000c0040000000200000000000000000000000000000000000000000000000000000000000000" ++
  "000000000300040000000000000000000000000000000000010000000200040000000000000000003900000000000000" ++
  "1600000011020800000000000000000001000000000000002b0000001102080001000000000000000100000000000000" ++
  "3f00000011020800020000000000000001000000000000000061736d5f65787465726e5f5f6370755f696e6974006173" ++
  "6d5f65787465726e5f5f6370755f626d69320061736d5f65787465726e5f5f6370755f6164780061736d5f6578746572" ++
  "6e5f5f6370755f626d69325f6164780025000000000000000200000003000000fcffffffffffffff2b00000000000000" ++
  "0200000004000000fcffffffffffffff33000000000000000200000005000000fcffffffffffffff0000000000000000" ++
  "01000000010000000000000000000000002e73796d746162002e737472746162002e7368737472746162002e74657874" ++
  "002e64617461002e627373002e72656c612e746578742e61736d5f65787465726e5f5f6370755f696e6974002e72656c" ++
  "612e696e69745f6172726179002e6273732e61736d5f65787465726e5f5f637075002e6e6f74652e474e552d73746163" ++
  "6b002e6e6f74652e676e752e70726f706572747900000000000000000000000000000000000000000000000000000000" ++
  "000000000000000000000000000000000000000000000000000000000000000000000000000000001b00000001000000" ++
  "060000000000000000000000000000004000000000000000000000000000000000000000000000000100000000000000" ++
  "000000000000000021000000010000000300000000000000000000000000000040000000000000000000000000000000" ++
  "000000000000000001000000000000000000000000000000270000000800000003000000000000000000000000000000" ++
  "400000000000000000000000000000000000000000000000010000000000000000000000000000003100000001000000" ++
  "060000000000000000000000000000004000000000000000390000000000000000000000000000001000000000000000" ++
  "00000000000000002c000000040000004000000000000000000000000000000090010000000000004800000000000000" ++
  "0b0000000400000008000000000000001800000000000000510000000e00000003000000000000000000000000000000" ++
  "800000000000000008000000000000000000000000000000080000000000000008000000000000004c00000004000000" ++
  "40000000000000000000000000000000d80100000000000018000000000000000b000000060000000800000000000000" ++
  "18000000000000005d000000080000000300000000000000000000000000000088000000000000000300000000000000" ++
  "000000000000000001000000000000000000000000000000720000000100000000000000000000000000000000000000" ++
  "880000000000000000000000000000000000000000000000010000000000000000000000000000008200000007000000" ++
  "020000000000000000000000000000008800000000000000200000000000000000000000000000000800000000000000" ++
  "0000000000000000010000000200000000000000000000000000000000000000a8000000000000009000000000000000" ++
  "0c0000000300000008000000000000001800000000000000090000000300000000000000000000000000000000000000" ++
  "380100000000000058000000000000000000000000000000010000000000000000000000000000001100000003000000" ++
  "00000000000000000000000000000000f001000000000000950000000000000000000000000000000100000000000000" ++
  "0000000000000000"

/-- The flags of the flag object, traced in the checked link (`-y`). -/
def cpuFlagSymbols : Array String :=
  #["asm_extern__cpu_bmi2", "asm_extern__cpu_adx", "asm_extern__cpu_bmi2_adx"]

def cpuFlagsBytes : ByteArray := Id.run do
  let digit (c : Char) : UInt8 :=
    if '0' ≤ c && c ≤ '9' then (c.toNat - '0'.toNat).toUInt8 else (c.toNat - 'a'.toNat + 10).toUInt8
  let cs := cpuFlagsHex.toList.toArray
  let mut out := ByteArray.empty
  for i in [0:cs.size / 2] do
    out := out.push (16 * digit cs[2 * i]! + digit cs[2 * i + 1]!)
  return out

/-- The flag object, which defines the gates' flags and sets them from `cpuid` when the image is
initialized (`AsmExtern.CpuFlags`). It is a `moreLinkObjs` of `AsmExtern`, so every image that links a module
of the library links it once; the image check accepts it as a link input only with exactly the
bytes `AsmExtern.CpuFlags.object`. -/
target asm_extern_cpuflags pkg : FilePath := Job.async do
  let o := pkg.buildDir / "asm_extern" / "cpu_flags.o"
  IO.FS.createDirAll (pkg.buildDir / "asm_extern")
  IO.FS.writeBinFile o cpuFlagsBytes
  setTrace (.ofHash (Hash.ofString cpuFlagsHex) "asm_extern flag object")
  return o

@[default_target] lean_lib AsmExtern where
  nativeFacets := fun shouldExport =>
    #[if shouldExport then `module.asm_extern.facetcheck.export else `module.asm_extern.facetcheck]
  moreLinkObjs := #[asm_extern_cpuflags]

/-- The object check: `asm_extern_objcheck <expected.json> <S.o>`. -/
@[default_target] lean_exe asm_extern_objcheck where
  root := `AsmExtern.ObjCheck.Main

/-- The certificate reader:
`asm_extern_read <request.json> <out-dir>`, run once per library by the `asm_extern.read` facet. -/
lean_exe asm_extern_read where
  root := `AsmExternTools.Read

/-- The linked-image check:
`asm_extern_imagecheck <request.json>`, run by `lake run asm_extern_imagecheck` after the checked
link. (The target has another name than the script.) -/
lean_exe asm_extern_imagecheck_exe where
  exeName := "asm_extern_imagecheck"
  root := `AsmExternTools.ImageCheck

/-!
## The `asm_extern.read` library facet and the `asm_extern.o` module facet

`@[asm_extern]` stores, for each routine, a certificate `foo._asm_verified` and a manifest
`foo._asm_manifest` in the module. Both facets run on every build: they
cache no check result, so nothing left in `.lake` by an earlier build (or restored from an
artifact cache) is trusted. For a library, `asm_extern.read`:
1. checks the supported configuration (manual, "The supported configuration"): no
   compiler-affecting environment variable (`LEAN_CC`, `CCC_OVERRIDE_OPTIONS`, …); the C backend;
   the toolchain's C compiler targets `x86_64-*-linux-gnu`, and a probe compiled with the library's
   flags is LP64 x86-64 Linux; `moreLeancArgs` within an exact allowlist; `weakLeancArgs`,
   `moreLinkArgs` and `weakLinkArgs` empty, on the library and every package, library and executable
   of its package and of the root package; no `bootstrap` package; GNU `as` and `ld`, and LLVM 15's
   `llvm-objdump` and `llvm-readobj`;
2. runs the reader `asm_extern_read` of the `asm_extern` package (not any executable of that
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
prototype in the module's C file against the one the reader derived from the final
signature. It links the objects with `ld -r`, after checking that each still has the digest of the
bytes that were checked, and runs the aggregate check, which writes the member record (the
aggregate's digest, and which member carries each `.text.S`). Its trace is the aggregate's digest,
the records' digest and the configuration.

To use it from another package, declare the facet's type and add it to the library's native facets:
```
module_data asm_extern.o : FilePath

lean_lib MyLib where
  globs := #[.submodules `MyLib]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]
```
Executables then link the assembly of every module they import (a library with routines that
omits the facet is diagnosed before the link, see "The missing-facet diagnosis"). The interpreter (`#eval`) cannot
call these functions unless the module is loaded as native code. Only x86-64 Linux (ELF) is
supported.
-/

/-- The options allowed in `moreLeancArgs`. Everything else is an error. -/
def leancAllowlist : Array String :=
  #["-O0", "-O1", "-O2", "-O3", "-Os", "-g", "-g0", "-fomit-frame-pointer",
    "-fno-omit-frame-pointer"]

/-- Environment variables that change what the C compiler or the linker does without appearing
in Lake's argument lists, or (`LAKE_OVERRIDE_LEAN`) which Lean installation, and so which runtime,
Lake selects instead of the one it is co-located with. The build fails if any is set. -/
def compilerEnvVars : Array String :=
  #["LEAN_CC", "CCC_OVERRIDE_OPTIONS", "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH",
    "OBJC_INCLUDE_PATH", "OBJCPLUS_INCLUDE_PATH", "COMPILER_PATH", "GCC_EXEC_PREFIX",
    "LIBRARY_PATH", "LEAN_AR", "LAKE_OVERRIDE_LEAN"]

/-- The configuration probe: compiled with the library's C flags, it fails unless the target is
LP64 x86-64 Linux with a 64-bit `size_t`. `size_t` is the type Lean's C uses for `USize`
(manual, "The call profile", B7); it comes from `<stddef.h>`, as in `lean/lean.h`, which the probe
then includes. (That `System.Platform.numBits` is 64 is checked separately, `checkConfig`.) -/
def probeSource : String :=
  "#include <stddef.h>\n\
   #include <limits.h>\n\
   _Static_assert(sizeof(void*) == 8, \"asm_extern: pointers must be 64 bits\");\n\
   _Static_assert(sizeof(size_t) * CHAR_BIT == 64, \"asm_extern: size_t must be 64 bits\");\n\
   #if !defined(__x86_64__) || !defined(__linux__) || defined(_WIN32)\n\
   #error \"asm_extern: the target must be x86-64 Linux\"\n\
   #endif\n\
   #include <lean/lean.h>\n"

/-- The source of a module's object when it has no routines (`AsmExtern.Emit.emptySource`, which
a lakefile cannot import): the stack note and the SHSTK property note
(`AsmExtern.Emit.shstkNote`). -/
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
def sha256File (f : FilePath) : IO String := do
  let out ← IO.Process.output { cmd := "sha256sum", args := #[f.toString] }
  unless out.exitCode == 0 do throw <| IO.userError s!"sha256sum failed on {f}: {out.stderr}"
  return (out.stdout.splitOn " ").headD ""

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

/-- The `asm_extern` package, which provides the facets and their executables: the package
whose directory is this lakefile's (`__dir__`). It is not found by name, because a root package may
itself be named `asm_extern`, and Lake resolves that name to the root package. -/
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

/-- The executable `name` of the `asm_extern` package. A target of the same name in another
package is never used. -/
def asmExe (name : Lean.Name) : FetchM LeanExe := do
  let pkg ← asmPackage
  let some exe := pkg.findLeanExe? name
    | error s!"asm_extern: the package `asm_extern` has no executable `{name}`"
  return exe

/-- The supported configuration (manual, "The supported configuration"), for `lib`. Returns a
description of the configuration and of the tools, for the traces. -/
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
  -- `System.Platform.numBits`, as the running Lake process's runtime reports it. That is the
  -- runtime images link only when Lake is co-located with the selected Lean installation (Lake's
  -- default for a toolchain; `LAKE_OVERRIDE_LEAN`, which selects another, is rejected below): `USize` is encoded as 64 bits, which covers every register value
  -- only at 64. `ASM_EXTERN_TESTING_ASSUME_32BIT` (testing) makes this check fail; it can only
  -- make the build stricter.
  let bits := if (← IO.getEnv "ASM_EXTERN_TESTING_ASSUME_32BIT").isSome then 32
    else System.Platform.numBits
  unless bits == 64 do
    error s!"asm_extern: the toolchain's Lean runtime reports `System.Platform.numBits = {bits}`, \
      but the supported configuration requires 64 (`USize` is passed as a 64-bit `size_t`)"
  -- Then the environment, and the compiler: the target and the probe are checked first, so that
  -- each has a fixture of its own.
  let set ← compilerEnvVars.filterM fun v => return (← IO.getEnv v).isSome
  unless set.isEmpty do
    error s!"asm_extern: the environment variables {", ".intercalate (set.toList.map (s!"`{·}`"))} \
      must be unset (they change the C compiler's or the linker's behaviour, or the Lean \
      installation that Lake selects, outside Lake's arguments; checked: {" ".intercalate compilerEnvVars.toList})"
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
  -- checked too. The image check runs this for the library of every module linked into an image,
  -- so every package that contributes to an image is checked.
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
  return s!"backend={lib.backend} cc={lean.cc} machine={machine} numBits={bits} \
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
    let req := Lean.Json.mkObj [("schema", "asm_extern.read-request"), ("version", (1 : Nat)),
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
  /-- The assembler's flags for this routine (`AsmExtern.Emit.asFlagsFor` of its capability
  set). -/
  asFlags : Array String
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
        (← inv.getObjValAs? Nat "version") == 1 do throw "the inventory is not version 1"
    let entries ← (← inv.getObjVal? "records").getArr?
    let mine ← entries.filterM fun e => return (← decodeName (← e.getObjVal? "module")) == mod.name
    let #[entry] := mine | throw "the inventory does not list the module exactly once"
    unless (← entry.getObjValAs? String "sha256") == digest do
      throw s!"their SHA-256 is {digest}, but the inventory lists {← entry.getObjValAs? String "sha256"}"
    let j ← Lean.Json.parse text
    unless (← j.getObjValAs? String "schema") == "asm_extern.module-records" &&
        (← j.getObjValAs? Nat "version") == 2 do throw "they are not module records, version 2"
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
                asFlags := ← r.getObjValAs? (Array String) "asFlags",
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
    let invBytes ← IO.FS.readBinFile invFile
    let invSha ← sha256Bytes invBytes
    let inv ← match Lean.Json.parse (String.fromUTF8? invBytes |>.getD "") with
      | .ok j => pure j
      | .error e => error s!"asm_extern: cannot read the inventory {invFile}: {e}"
    let config := (inv.getObjValAs? String "configuration").toOption.getD ""
    let recFile := readDir mod.lib / "modules" / s!"{mod.name}.json"
    let recBytes ← try IO.FS.readBinFile recFile catch _ =>
      error s!"asm_extern: the reader wrote no records for `{mod.name}` ({recFile} is missing)"
    let (digest, flags, recs) ← checkRecords mod inv recBytes
    -- The `include_asm` guard: each recorded input file still has its recorded hash.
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
    let assemble (flags : Array String) (o s : FilePath) :=
      proc { cmd := "as", args := flags ++ #["-o", o.toString, s.toString] }
    let aggregate (evidence : Array (String × String)) := do
      proc { cmd := checker.toString,
             args := #["--aggregate", (dir / "members.json").toString, oFile.toString] ++
               evidence.map (·.2) }
        (quiet := true)
      let aggHash ← sha256File oFile
      -- The binding: which reader record and inventory this aggregate,
      -- its member record and its evidence were checked against, in this run of the facet.
      let evJson ← evidence.mapM fun (sym, ev) => do
        return Lean.Json.mkObj [("symbol", sym), ("evidence", ev), ("sha256", ← sha256File ev)]
      let binding := Lean.Json.mkObj [("schema", "asm_extern.aggregate-binding"),
        ("version", (1 : Nat)), ("module", encodeName mod.name), ("aggregate", oFile.toString),
        ("sha256", aggHash), ("records", Lean.Json.mkObj [("path", recFile.toString),
          ("sha256", digest)]),
        ("inventory", Lean.Json.mkObj [("path", invFile.toString), ("sha256", invSha)]),
        ("members", Lean.Json.mkObj [("path", (dir / "members.json").toString),
          ("sha256", ← sha256File (dir / "members.json"))]),
        ("evidence", Lean.Json.arr evJson)]
      IO.FS.writeFile (dir / "binding.json") (binding.pretty ++ "\n")
      setTrace (.ofHash (Hash.ofString s!"{aggHash} {digest} {config}")
        s!"asm_extern object {aggHash}, records {digest}")
      return oFile
    if recs.isEmpty then
      let sFile := dir / "empty.s"
      -- `AsmExtern.Emit.emptySource`: the stack note and the SHSTK note, so that the
      -- empty object does not clear the SHSTK property of a link. The aggregate check requires it.
      IO.FS.writeFile sFile emptySource
      assemble flags oFile sFile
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
      assemble r.asFlags o sFile
      -- The object check against the certified literal; it writes the evidence.
      proc { cmd := checker.toString,
             args := #["--evidence", ev.toString, expected.toString, o.toString] }
        (quiet := true)
      -- The evidence is of exactly the bytes about to be linked.
      let checked := match Lean.Json.parse (← IO.FS.readFile ev) with
        | .ok j => (j.getObjValAs? String "objectSha256").toOption
        | .error _ => none
      unless checked == some (← sha256File o) do
        error s!"asm_extern: `{o}` is not the object that the object check accepted"
      -- The C prototype, as derived by the reader from the final signature.
      let decls := cLines.filter (declaresSym sym)
      match decls with
      | [line] =>
        unless line.trimAscii.toString == r.cPrototype do
          error s!"asm_extern: the C prototype of `{sym}` in {cName} is \
            `{line.trimAscii}`, but its final signature gives `{r.cPrototype}`"
      | [] => error s!"asm_extern: {cName} declares no C prototype for `{sym}`"
      | _ => error s!"asm_extern: {cName} declares `{sym}` more than once"
      objs := objs.push o.toString
      evidence := evidence.push (sym, ev.toString)
    proc { cmd := "ld", args := #["-r", "-o", oFile.toString] ++ objs }
    -- The aggregate holds exactly the checked routines; this writes the member record.
    aggregate evidence

/-! ## The missing-facet diagnosis

A library whose modules have `@[asm_extern]` routines must list `asm_extern.o` among its native
facets. Without it, nothing of this package runs for the library, and the routines' symbols are
undefined when an executable that imports it is linked. So `AsmExtern`'s own native facets are
`asm_extern.facetcheck` and `asm_extern.facetcheck.export`: each returns Lake's C object of the
module (`Module.oFacet` and `Module.oExportFacet`, the defaults, the same job and path), and for
`AsmExtern.Attr`, which every module with routines imports, when Lake fetches it to compute the
link of a module `R` (`Module.linkInfoExport`, `Module.linkInfoNoExport`), it first checks `R` and
every module it imports: a module that imports `AsmExtern.Attr`, whose library's native facets omit
`asm_extern.o` and has no `moreLinkObjs`, must define no routine (an `X._asm_manifest` in its
`.olean` parts) that the C file of another linked module calls. Otherwise the link fails before the linker runs, with the lines to add to the
lakefile. This is a diagnosis only: it can fail a build but accepts nothing, and the image check
treats the two facets as the C objects they return. -/

/-- The name of the `asm_extern.o` facet, as a library's `nativeFacets` lists it. -/
def objFacet : Lean.Name := `module.asm_extern.o

/-- The module whose link computation this facet is fetched for: the root `R` and whether Lake
links it with exported symbols, if the fetch comes directly from `R`'s `linkInfoExport` or
`linkInfoNoExport` facet (as in `recComputeModuleLinkInfo`). -/
def linkRoot? : FetchM (Option (Module × Bool)) := do
  let ws ← getWorkspace
  -- The innermost key is this facet's own; the next is the facet that fetched it.
  let some parent := (← getCallStack).drop 1 |>.head? | return none
  let .facet (.packageModule pkg m) f := parent | return none
  unless f == Module.linkInfoExportFacet || f == Module.linkInfoNoExportFacet do return none
  let some p := ws.packages.find? (·.keyName == pkg) | return none
  let root? := (p.leanExes.findSome? (·.isRoot? m)) <|> p.findModule? m
  return root?.map (·, f == Module.linkInfoExportFacet)

/-- The routines of a module: the declarations `X` with a manifest `X._asm_manifest` in the
`.olean` parts of its build result `a`. -/
def routinesOf (a : ModuleOutputArtifacts) : IO (Array Lean.Name) := do
  -- The parts of a `module` share objects, so they are read together (`readModuleDataParts`).
  let parts := match a.oleanServer?, a.oleanPrivate? with
    | some s, some p => #[a.olean.path, s.path, p.path]
    | _, _ => #[a.olean.path]
  let mut decls : Array Lean.Name := #[]
  for (md, _) in ← Lean.readModuleDataParts parts do
    for n in md.constNames do
      if let .str d "_asm_manifest" := n then
        unless decls.contains d do decls := decls.push d
  return decls

/-- The error for the modules `bad` (each with its routines) of the link of `root`. -/
def missingFacetMessage (root : Module) (bad : Array (Module × Array Lean.Name)) : String := Id.run do
  let sameLib (a b : LeanLib) := a.pkg.dir == b.pkg.dir && a.name == b.name
  -- What is linked: the executable whose root `root` is, if it is one.
  let linked := match root.pkg.findLeanExe? root.lib.name with
    | some exe => if exe.root.name == root.name then s!"the executable `{exe.name}`"
      else s!"the link of `{root.name}`"
    | none => s!"the link of `{root.name}`"
  let mut libs : Array LeanLib := #[]
  for (m, _) in bad do
    unless libs.any (sameLib · m.lib) do libs := libs.push m.lib
  let mut msgs : Array String := #[]
  for lib in libs do
    let mine := bad.filter (sameLib ·.1.lib lib)
    let mods := ", ".intercalate <| mine.toList.map fun (m, _) => s!"`{m.name}`"
    let syms := mine.foldl (fun acc (_, ds) => acc ++ ds.map (·.mangle "asm_extern_")) #[]
    let symText := ", ".intercalate <| (syms.toList.take 3).map (s!"`{·}`")
    let symText := symText ++ (if syms.size > 3 then ", …" else "") ++
      (if syms.size == 1 then " is" else " are")
    let has := if mine.size == 1 then "has" else "have"
    let custom := (lib.nativeFacets true).map (·.name) != #[Module.oExportFacet] ||
      (lib.nativeFacets false).map (·.name) != #[Module.oFacet]
    let file := lib.pkg.relConfigFile
    let msg := s!"asm_extern: {mods} {has} `@[asm_extern]` routines, but the library \
      `{lib.name}` (package `{lib.pkg.baseName}`) does not build them: its `nativeFacets` do not \
      include the facet `asm_extern.o`, so {linked} would not link ({symText} undefined). "
    let advice := if file.extension == some "toml" then
        s!"A `lakefile.toml` cannot add the facet: replace {file} by a `lakefile.lean` that \
          declares the library with these lines:"
      else
        s!"Add to {file}" ++ (if custom then ", keeping the facets the library already lists:"
          else ", keeping the library's other fields:")
    msgs := msgs.push <| msg ++ advice ++ s!"\n\nmodule_data asm_extern.o : FilePath\n\n\
      lean_lib {lib.name} where\n  nativeFacets := fun shouldExport =>\n    \
      #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]\n\n\
      (The `module_data` line goes once in the lakefile, before the library.)"
  return "\n\n".intercalate msgs.toList

/-- The check of the link of `root` (see above). -/
def missingFacetJob (root : Module) (shouldExport : Bool) : FetchM (Job Unit) := do
  let imps ← (← root.transImports.fetch).await
  let linked := #[root] ++ imps
  let mut jobs := #[]
  for m in linked do
    if (m.nativeFacets shouldExport).any (·.name == objFacet) then continue
    unless m.lib.moreLinkObjs.isEmpty do continue
    let mi ← (← m.transImports.fetch).await
    unless mi.any (·.name == `AsmExtern.Attr) do continue
    jobs := jobs.push <| (← m.elabArts.fetch).map (sync := true) (m, ·)
  -- The C files of the linked modules, which the link compiles anyway.
  let mut cJobs := #[]
  for m in linked do
    cJobs := cJobs.push (← m.c.fetch)
  (Job.collectArray jobs).zipWith (·, ·) (Job.collectArray cJobs) |>.mapM fun (arts, cs) => do
    let mut found := #[]
    for (m, a) in arts do
      let ds ← routinesOf a
      unless ds.isEmpty do found := found.push (m, ds)
    if found.isEmpty then return
    -- Only a routine that live code calls makes the link fail. The defining module's own C always
    -- refers to it (its `___boxed` wrapper), which the linker discards when nothing uses it, as in
    -- a document that only elaborates routines. So the evidence is a call from the C file of
    -- another linked module. (A routine called only from its own module is not diagnosed here; its
    -- link fails with the linker's undefined symbol.)
    let texts : Array (Lean.Name × String) ← (linked.zip cs).mapM fun (m, c) => do
      return (m.name, ← (IO.FS.readFile c : IO String))
    let calledFrom (owner d : Lean.Name) :=
      let sym := d.mangle "asm_extern_"
      texts.any fun (n, (t : String)) => n != owner && (t.splitOn s!"{sym}(").length > 1
    let bad := found.filterMap fun (m, ds) =>
      let ds := ds.filter (calledFrom m.name)
      if ds.isEmpty then none else some (m, ds)
    unless bad.isEmpty do error (missingFacetMessage root bad)

/-- The facets `asm_extern.facetcheck` and `asm_extern.facetcheck.export` (see above). -/
def facetCheck (exported : Bool) (mod : Module) : FetchM (Job FilePath) := do
  let oJob ← if exported then mod.oExport.fetch else mod.o.fetch
  unless mod.name == `AsmExtern.Attr do return oJob
  let some (root, shouldExport) ← linkRoot? | return oJob
  let check ← withRegisterJob s!"{root.name}:asm_extern.facetcheck" <|
    missingFacetJob root shouldExport
  return oJob.zipWith (fun o _ => o) check

-- Not memoized: each link computation that fetches them runs its own check.
@[«module_facet»] abbrev facetcheck_modFacet : ModuleFacetDecl :=
  .mk (Module.facetKind ++ `asm_extern.facetcheck) <|
    mkFacetJobConfig (memoize := false) (facetCheck false)

@[«module_facet»] abbrev facetcheckExport_modFacet : ModuleFacetDecl :=
  .mk (Module.facetKind ++ `asm_extern.facetcheck.export) <|
    mkFacetJobConfig (memoize := false) (facetCheck true)

/-! ## The image check and the checked link invocation

`lake run asm_extern_imagecheck TARGET…`, for each target, an
executable `exe` or the shared library of a library, `lib:shared`:
1. builds what the target links (the modules' objects and facet aggregates: so the
   `asm_extern.read` and `asm_extern.o` facets run, with all their checks, in this invocation);
2. checks the supported configuration for the library of every module linked into the
   image, which covers each such library's package (every package, library and executable of it)
   and the root package;
3. classifies Lake's link inputs: the facet aggregate of a linked module (whose SHA-256 must be the
   one its member record holds), the C object of a linked module, the flag object
   (`AsmExtern.CpuFlags`, from `AsmExtern`'s `moreLinkObjs`, whose bytes must be the fixed
   object), or another input;
4. compiles each linked module's C file again, with the toolchain's C compiler and the checked
   arguments (Lake's own for the module, with `weakLeancArgs` empty), as many at a time as there
   are processors, and requires the result to be byte-identical to the object that is linked: an
   object built under other options, or restored from elsewhere, is caught, and nothing is
   deleted. (This relies on the compiler being deterministic; if it is not, the check fails
   closed.) The object records the base name of the C file it was compiled from, which is the
   build directory's `<module>.c` or, with Lake's artifact cache, the cache's `<hash>.c`; if the
   compilation from the build result's path does not match, the same bytes are compiled under the
   other name, and the image record holds the name that matched (`compiledAs`);
5. runs the certificate reader on every module linked into the image (not only those an audited
   library imports), so that every module's reserved extern symbols, inline patterns,
   certificates and manifests are checked, and their routines and C prototypes are known;
6. performs the link itself, with Lake's link command for the target (the same arguments, the
   checked empty flag lists), adding only the linker's diagnostics: the map (`-Map`), the input
   trace (`--trace`), the discarded sections (`--print-gc-sections`) and the symbol trace of every
   routine and every routine's fallback symbol (`-y S`). It records the exact command and the SHA-256 of every input the linker
   consumed: each caller object, each aggregate, and every archive, shared library and other
   file;
7. runs `asm_extern_imagecheck` (the ELF checks, `AsmExtern.ImageCheck`) on the image it linked.

The checked image is `.lake/build/asm_extern/image/<target>/<file>`, not the file Lake links
itself, and `image.json` beside it is its record. Only an image that passed this is image-checked.
-/

/-- The routines' symbol prefix. -/
def symbolPrefix : String := "asm_extern_"

/-- What an image check links. -/
inductive ImageTarget where
  | exe (exe : LeanExe)
  | shared (lib : LeanLib)

def ImageTarget.name : ImageTarget → String
  | .exe e => e.name.toString
  | .shared l => s!"{l.name}:shared"

/-- The target's identity: its kind, its package and its name. -/
def ImageTarget.identity : ImageTarget → String × String × String
  | .exe e => ("exe", e.pkg.baseName.toString, e.name.toString)
  | .shared l => ("shared", l.pkg.baseName.toString, l.name.toString)

def ImageTarget.identityJson (t : ImageTarget) : Lean.Json :=
  let (kind, pkg, name) := t.identity
  Lean.Json.mkObj [("kind", kind), ("package", pkg), ("name", name)]

/-- A path component for `s`: `/`, `%` and `\` are escaped (as `%` and the code point), and so
are the components `.` and `..`, so that distinct strings give distinct components. -/
def escapeComponent (s : String) : String :=
  if s == "." || s == ".." then s.foldl (fun acc c => acc ++ s!"%{c.toNat}") ""
  else s.foldl (fun acc c =>
    if c == '/' || c == '%' || c == '\\' then acc ++ s!"%{c.toNat}" else acc.push c) ""

/-- The image check's directory for `t`: `image/<kind>/<package>/<name>`, one per identity, so
that, for example, `Foo:shared` and an executable named `Foo_shared` do not share it. -/
def imageDir (ws : Workspace) (t : ImageTarget) : FilePath :=
  let (kind, pkg, name) := t.identity
  ws.root.buildDir / "asm_extern" / "image" / kind / escapeComponent pkg / escapeComponent name

def resolveImageTarget (ws : Workspace) (t : String) : Except String ImageTarget :=
  match t.dropSuffix? ":shared" with
  | some l => match ws.findLeanLib? l.toString.toName with
    | some lib => pure (.shared lib)
    | none => throw s!"asm_extern_imagecheck: no library `{l}` in the workspace"
  | none => match ws.findLeanExe? t.toName with
    | some exe => pure (.exe exe)
    | none => throw s!"asm_extern_imagecheck: no executable `{t}` in the workspace (a shared \
        library is named `LIB:shared`)"

/-- The aggregate of module `m` that the `asm_extern.o` facet writes. -/
def aggregatePath (m : Module) : FilePath :=
  m.pkg.buildDir / "asm_extern" / m.name.toString / "asm_extern.o"

/-- SHA-256 digests of `files` (by `sha256sum`, in batches). -/
def sha256Files (files : Array String) : JobM (Array String) := do
  let mut out := #[]
  for chunk in (List.range ((files.size + 255) / 256)).map (fun i => files.extract (256 * i) (256 * i + 256)) do
    let text ← runOut "sha256sum" chunk
    let lines := (text.splitOn "\n").filter (· ≠ "")
    unless lines.length == chunk.size do error "asm_extern: sha256sum: unexpected output"
    out := out ++ (lines.map fun l => (l.splitOn " ").headD "").toArray
  return out

/-- The number of processors this process may run on (`nproc`, which honours the CPU affinity), at
least 1. -/
def processors : IO Nat := do
  let out ← IO.Process.output { cmd := "nproc" }
  return max 1 ((out.stdout.trimAscii.toString.toNat?).getD 1)

/-- The memory this process may still use, in bytes: `MemAvailable` of `/proc/meminfo`, and, under
cgroup v2, the room left below `memory.max` in its cgroup and in each enclosing cgroup (a job run
under a memory cap sees the host's `MemAvailable`, not its cap). -/
def availableMemory : IO Nat := do
  let num (t : String) : Option Nat := ((t.trimAscii.toString.splitOn " ").headD "").toNat?
  let read (f : FilePath) : IO (Option String) := do
    try some <$> IO.FS.readFile f catch _ => pure none
  let meminfo := ((← read "/proc/meminfo").getD "").splitOn "\n"
  let mut avail := ((meminfo.findSome? fun l =>
    (l.dropPrefix? "MemAvailable:").bind (num ·.toString)).getD 0) * 1024
  -- The cgroup v2 line of `/proc/self/cgroup` is `0::PATH`.
  let some path := ((← read "/proc/self/cgroup").getD "").splitOn "\n" |>.findSome?
    fun l => (l.dropPrefix? "0::").map (·.toString) | return avail
  let mut parts := (path.splitOn "/").filter (· != "")
  repeat
    let dir := FilePath.mk "/sys/fs/cgroup" / "/".intercalate parts
    if let (some mx, some cur) := ((← read (dir / "memory.max")).bind num,
        (← read (dir / "memory.current")).bind num) then
      avail := min avail (mx - cur)
    if parts.isEmpty then break
    parts := parts.dropLast
  return avail

/-- Run `cmds`, at most `n` at a time, each as soon as an earlier one has finished; their
outputs, in the order of `cmds`. Each runs in a dedicated thread, since it only waits for its
process. -/
def runPool (n : Nat) (cmds : Array IO.Process.SpawnArgs) :
    IO (Array (Except IO.Error IO.Process.Output)) := do
  let next ← IO.mkRef 0
  let worker : IO (Array (Nat × Except IO.Error IO.Process.Output)) := do
    let mut done := #[]
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      let some c := cmds[i]? | break
      done := done.push (i, ← (IO.Process.output c).toBaseIO)
    return done
  let tasks ← (List.range (max 1 (min n cmds.size))).toArray.mapM fun _ =>
    IO.asTask worker (prio := .dedicated)
  let mut out : Array (Option (Except IO.Error IO.Process.Output)) := cmds.map fun _ => none
  for t in tasks do
    for (i, r) in ← IO.ofExcept t.get do
      out := out.set! i (some r)
  return out.map (·.getD (.error (.userError "asm_extern: a command was not run")))

/-- The identity of the toolchain: its commit and its sysroot. The image record holds it, and the
replay of the image requires the same toolchain (whose `.olean` parts both read). -/
def toolchainJson (lean : LeanInstall) : Lean.Json :=
  Lean.Json.mkObj [("githash", lean.githash), ("sysroot", lean.sysroot.toString)]

/-- The image check of `t` (see above): returns the path of the image record. -/
def imageCheckJob (t : ImageTarget) : FetchM (Job FilePath) :=
  withRegisterJob s!"{t.name}:asm_extern_imagecheck" do
  let ws ← getWorkspace
  let checkerJob ← (← asmExe `asm_extern_imagecheck_exe).exe.fetch
  let readerJob ← (← asmExe `asm_extern_read).exe.fetch
  -- What Lake links for the target, as `LeanExe.recBuildExe` and `LeanLib.recBuildShared` do.
  let (linked, infoJob, outName, shared, sharedLean, exeArgs) ← match t with
    | .exe exe =>
      let info ← if exe.supportInterpreter then exe.root.linkInfoExport.fetch
        else exe.root.linkInfoNoExport.fetch
      let imps ← (← exe.root.transImports.fetch).await
      let linked := #[exe.root] ++ imps.filter (·.name != exe.root.name)
      pure (linked, info.map (sync := true) fun i => (i.objs, i.libs, i.args),
        exe.file.fileName.getD exe.name.toString, false, exe.sharedLean, exe.exeOnlyLinkArgs)
    | .shared lib =>
      -- `LeanLib.recBuildShared` also links `moreLinkLibs` and the package's extern libraries;
      -- they are not supported, as for executables. (It links the shared libraries of the
      -- libraries the modules import too; the checked link does not, so calls into them are
      -- calls across components, which the image check rejects for routines.)
      unless lib.moreLinkLibs.isEmpty && lib.pkg.externLibs.isEmpty do
        error s!"imagecheck: `{lib.name}:shared` links `moreLinkLibs` or extern libraries, \
          which are not supported"
      let mods ← (← lib.modules.fetch).await
      let mut objJobs := #[]
      for m in mods do
        for f in m.nativeFacets true do
          objJobs := objJobs.push (← f.fetch m)
      for o in lib.moreLinkObjs do
        objJobs := objJobs.push (← o.fetchIn lib.pkg)
      let info := (Job.collectArray objJobs).map (sync := true) fun objs =>
        (objs, (#[] : Array Dynlib), lib.weakLinkArgs ++ lib.linkArgs)
      pure (mods, info, lib.sharedLibFile.fileName.getD lib.name.toString, true, true,
        (#[] : Array String))
  -- The dependencies of the reader run on every linked module: their imports outside the
  -- toolchain, and the parts and C file of each.
  let mut all : Array (Module × Bool) := #[]
  let mut seen : Lean.NameSet := {}
  for m in linked do
    unless seen.contains m.name do
      seen := seen.insert m.name
      all := all.push (m, true)
  for m in linked do
    for d in (← (← m.transImports.fetch).await) do
      unless seen.contains d.name do
        seen := seen.insert d.name
        all := all.push (d, false)
  let mut artJobs := #[]
  for (m, audit) in all do
    artJobs := artJobs.push <| (← m.elabArts.fetch).map (sync := true) (m, audit, ·)
  let mut irJobs := #[]
  for m in linked do
    irJobs := irJobs.push <| (← m.irArts.fetch).map (sync := true) (m, ·)
  -- The native objects of every linked module, from Lake's own facet jobs in this build (as
  -- `recComputeModuleLinkInfo` and `LeanLib.recBuildShared` collect them): each link input must be
  -- one of these, so a leftover aggregate or object supplied another way is not accepted.
  let shouldExport := match t with
    | .exe exe => exe.supportInterpreter
    | .shared _ => true
  let mut nativeJobs := #[]
  for m in linked do
    for f in m.nativeFacets shouldExport do
      nativeJobs := nativeJobs.push <| (← f.fetch m).map (sync := true) (m, f.name, ·)
  let dir := imageDir ws t
  let deps := checkerJob.zipWith (·, ·) <| readerJob.zipWith (·, ·) <| infoJob.zipWith (·, ·) <|
    (Job.collectArray artJobs).zipWith (·, ·) <| (Job.collectArray irJobs).zipWith (·, ·)
      (Job.collectArray nativeJobs)
  deps.mapM fun (checker, reader, (objs, libs, args), arts, irs, natives) => do
    let lean ← getLeanInstall
    if ← dir.pathExists then IO.FS.removeDirAll dir
    IO.FS.createDirAll (dir / "recompiled")
    -- 2. The configuration, for the library of every linked module (a library is identified by
    -- its package's directory and its name: two packages may have libraries of the same name).
    let mut libsDone : Array (FilePath × Lean.Name) := #[]
    for m in linked do
      let key := (m.lib.pkg.dir, m.lib.name)
      unless libsDone.contains key do
        libsDone := libsDone.push key
        discard <| checkConfig m.lib
    -- 3. The link inputs. Each object must be the result of a native facet of a linked module in
    -- this build: its C object (recompiled below) or its `asm_extern.o` aggregate; or the flag
    -- object, whose bytes the image check fixes. Anything else (another `moreLinkObjs`, an object
    -- or archive of another facet or target, an extern library) could contribute code that
    -- neither check covers, and is not supported.
    -- (`asm_extern.facetcheck` and `.export`, the native facets of `AsmExtern`, return the objects
    -- of `Module.oFacet` and `Module.oExportFacet`.)
    let cExport : Array Lean.Name := #[Module.oFacet, Module.oExportFacet, Module.coFacet,
      Module.coExportFacet, `module.asm_extern.facetcheck, `module.asm_extern.facetcheck.export]
    let cNoExport : Array Lean.Name := #[Module.oNoExportFacet, Module.coNoExportFacet]
    let mut callers : Array (Module × FilePath × Bool) := #[]
    let mut aggregates : Array (Module × FilePath) := #[]
    -- The flag object (`AsmExtern.CpuFlags`), which `AsmExtern`'s `moreLinkObjs` adds once to
    -- every image that links a module of the library: accepted by its path, and the image check
    -- requires its bytes to be the fixed object.
    let flagsPath := (← asmPackage).buildDir / "asm_extern" / "cpu_flags.o"
    let mut flags : Option FilePath := none
    for o in objs do
      if o == flagsPath then
        if flags.isSome then error s!"imagecheck: the flag object `{o}` is linked twice"
        flags := some o
        continue
      let some (m, facet, _) := natives.find? (·.2.2 == o)
        | error s!"imagecheck: the link input `{o}` is not a native object of a module linked into \
            `{t.name}` (its C object or its `asm_extern.o` aggregate, from this build) or the flag \
            object: link inputs from other `moreLinkObjs`, other targets or other paths are not \
            supported"
      if facet == `module.asm_extern.o then
        aggregates := aggregates.push (m, o)
      else if cExport.contains facet then
        callers := callers.push (m, o, true)
      else if cNoExport.contains facet then
        callers := callers.push (m, o, false)
      else
        error s!"imagecheck: `{o}` is linked as the native facet `{facet}` of `{m.name}`, which \
          is not supported (only the C object facets and `asm_extern.o`)"
    unless libs.isEmpty do
      error s!"imagecheck: `{t.name}` links the libraries \
        {libs.toList.map (·.name)} (extern libraries or precompiled modules), which are not \
        supported"
    -- 4. Each caller object against its checked recompilation. The object records the base name
    -- of the C file it was compiled from (its `STT_FILE` symbol): Lake compiles the C file in the
    -- build directory (`<module>.c`), or, with the artifact cache, the cache's copy (`<hash>.c`),
    -- and the cache, keyed by the inputs, may hold either object. So the C file is compiled from
    -- the path of its build result and, if that does not match, from copies of the same bytes
    -- under the other of these two names; one of the results must be byte-identical.
    let mut cmds := #[]
    let mut cBytes : Array ByteArray := #[]
    let mut cFiles : Array (Module × FilePath × FilePath × FilePath) := #[]
    -- For each caller: the other names, each with its copy, its object and the compiler's arguments.
    let mut alts : Array (Array (String × FilePath × FilePath × Array String)) := #[]
    -- The name each object was compiled as (recorded in the image record).
    let mut compiledAs : Array String := #[]
    for (m, o, isExport) in callers do
      let some (_, ir) := irs.find? (·.1.name == m.name)
        | error s!"asm_extern: no build result for `{m.name}`"
      let some c := ir.c?
        | error s!"asm_extern: the build result of `{m.name}` has no C file"
      let bytes ← IO.FS.readBinFile c.path
      unless Hash.ofByteArray bytes == c.hash do
        error s!"asm_extern: the C file of `{m.name}` ({c.path}) differs from its build result"
      let ext := ((o.fileName.getD "").splitOn ".").drop 1 |> ".".intercalate
      let re := dir / "recompiled" / s!"{m.name}.{ext}"
      -- `Lake.Internal.buildLeanO`: `-I` the toolchain's include directory, its C flags, the
      -- (checked, empty) `weakLeancArgs`, and the module's `leancArgs`.
      let traceArgs := m.leancArgs ++ (if isExport then #["-DLEAN_EXPORTING"] else #[])
      let compile (src out : FilePath) := #["-c", "-o", out.toString, src.toString, "-I",
        lean.includeDir.toString] ++ lean.ccFlags ++ m.weakLeancArgs ++ traceArgs
      cmds := cmds.push (lean.cc.toString, compile c.path re)
      cFiles := cFiles.push (m, o, c.path, re)
      cBytes := cBytes.push bytes
      compiledAs := compiledAs.push (c.path.fileName.getD "")
      -- The other names: the build directory's (`Module.cFile`) and the cache's (`artifactPath`).
      let names := #[(m.cFile.fileName.getD ""), (artifactPath c.hash "c").toString].filter
        (· != (c.path.fileName.getD ""))
      alts := alts.push <| names.toList.eraseDups.toArray.map fun (name : String) =>
        let altDir := dir / "recompiled" / "as" / m.name.toString / name
        (name, altDir / name, altDir / s!"{name}.{ext}",
          compile (altDir / name) (altDir / s!"{name}.{ext}"))
    let run (cmds : Array (String × Array String)) := do
      (← runPool (← processors) <| cmds.map fun (cmd, args) => { cmd, args }).mapM fun
        | .ok out => pure out
        | .error e => error s!"asm_extern: could not run the C compiler: {e}"
    let outs ← run cmds
    -- The callers whose object is not the compilation from the build result's path, with the
    -- other names to try.
    let mut retry : Array (Nat × FilePath × FilePath × FilePath × ByteArray ×
      Array (String × FilePath × FilePath × Array String)) := #[]
    for (((((_, o, cFile, re), out), bytes), mAlts), i) in
        (((cFiles.zip outs).zip cBytes).zip alts).zipIdx do
      unless out.exitCode == 0 do
        error s!"asm_extern: the checked recompilation of {cFile} failed:\n{out.stderr}"
      let obj ← IO.FS.readBinFile o
      unless obj == (← IO.FS.readBinFile re) do
        for (_, src, _, _) in mAlts do
          IO.FS.createDirAll (src.parent.getD dir)
          IO.FS.writeBinFile src bytes
        retry := retry.push (i, o, cFile, re, obj, mAlts)
    let altOuts ← run <| retry.flatMap fun (_, _, _, _, _, mAlts) =>
      mAlts.map fun (_, _, _, args) => (lean.cc.toString, args)
    let mut rest := altOuts.toList
    for (i, o, cFile, re, obj, mAlts) in retry do
      let mut matched := none
      for (name, _, alt, _) in mAlts do
        let out :: more := rest | error "asm_extern: a recompilation was not run"
        rest := more
        unless out.exitCode == 0 do
          error s!"asm_extern: the checked recompilation of {cFile} (as {alt}) failed:\n{out.stderr}"
        if matched.isNone && obj == (← IO.FS.readBinFile alt) then matched := some name
      let some name := matched
        | error s!"imagecheck: caller object `{o.fileName.getD o.toString}` does not match its \
            checked recompilation (from `{cFile}`, and from copies of it named \
            {mAlts.toList.map (·.1)}, with the checked arguments; the recompiled object is \
            {re}): it was built with other options, or restored from elsewhere. Remove it and \
            run `lake build` again"
      compiledAs := compiledAs.set! i name
    -- The aggregates, by their member records.
    let mut aggJson := #[]
    let mut libInvs : Array String := #[]
    for (m, o) in aggregates do
      let h ← sha256File o
      aggJson := aggJson.push <| Lean.Json.mkObj [("module", encodeName m.name),
        ("path", o.toString), ("sha256", h)]
      let inv := readDir m.lib / "inventory.json"
      unless libInvs.contains inv.toString do libInvs := libInvs.push inv.toString
    -- 5. The reader, on every linked module.
    let mut modules := #[]
    for (m, audit, a) in arts do
      modules := modules.push <| Lean.Json.mkObj [("module", encodeName m.name),
        ("isModule", a.isModule), ("audit", audit), ("parts", Lean.Json.arr (← partsOf m a))]
    let scan := dir / "scan"
    IO.FS.createDirAll scan
    let req := Lean.Json.mkObj [("schema", "asm_extern.read-request"), ("version", (1 : Nat)),
      ("library", s!"image {t.name}"), ("sysroot", lean.sysroot.toString),
      ("configuration", s!"image {t.name}"), ("modules", Lean.Json.arr modules)]
    IO.FS.writeFile (scan / "request.json") (req.pretty ++ "\n")
    proc { cmd := reader.toString, args := #[(scan / "request.json").toString, scan.toString] }
      (quiet := true)
    let inv ← match Lean.Json.parse (← IO.FS.readFile (scan / "inventory.json")) with
      | .ok j => pure j
      | .error e => error s!"asm_extern: cannot read the image's inventory: {e}"
    let symbols : Array String := match inv.getObjVal? "routines" >>= (·.getArr?) with
      | .ok rs => rs.filterMap fun r => (r.getObjValAs? String "symbol").toOption
      | .error _ => #[]
    -- The routines' fallback symbols, from the reader's records, traced like the routines.
    let mut fallbacks : Array String := #[]
    for e in ← (scan / "modules").readDir do
      let j ← match Lean.Json.parse (← IO.FS.readFile e.path) with
        | .ok j => pure j
        | .error err => error s!"asm_extern: cannot read the reader's record {e.path}: {err}"
      let rs := ((j.getObjVal? "routines").bind (·.getArr?)).toOption.getD #[]
      for r in rs do
        if let .ok fb := (r.getObjVal? "expected").bind (·.getObjValAs? String "fallback") then
          fallbacks := fallbacks.push fb
    -- 6. The checked link: Lake's command for the target (`buildLeanExeSync`,
    -- `buildLeanSharedLibSync`), with the linker's diagnostics added.
    -- The image goes in a directory of its own, so that no executable or library name (an
    -- `exeName` of `image.json`, say) can collide with the records beside it.
    IO.FS.createDirAll (dir / "elf")
    let out := dir / "elf" / outName
    let libs ← if shared then pure #[] else mkLinkOrder libs
    let mut lakeArgs := objs.map (·.toString)
    for l in libs do
      if let some d := l.dir? then lakeArgs := lakeArgs.push s!"-L{d}"
      lakeArgs := lakeArgs.push s!"-l{l.name}"
    lakeArgs := lakeArgs ++ exeArgs ++ args ++ #["-L", lean.leanLibDir.toString] ++
      lean.ccLinkFlags sharedLean
    let diag := #[s!"-Wl,-Map={dir / "link.map"}", "-Wl,--trace", "-Wl,--print-gc-sections"] ++
      (symbols ++ fallbacks ++ cpuFlagSymbols).map (s!"-Wl,-y,{·}")
    let rsp := dir / "link.rsp"
    IO.FS.writeFile rsp <| "".intercalate <| (lakeArgs ++ diag).toList.map fun a =>
      "\"" ++ (a.foldl (fun s c => if c == '\\' || c == '"' then s.push '\\' |>.push c else s.push c) "") ++ "\"\n"
    let cmdArgs := (if shared then #["-shared"] else #[]) ++ #["-o", out.toString, s!"@{rsp}"]
    let res ← IO.Process.output { cmd := lean.cc.toString, args := cmdArgs }
    IO.FS.writeFile (dir / "link.out") res.stdout
    IO.FS.writeFile (dir / "link.err") res.stderr
    unless res.exitCode == 0 do
      error s!"asm_extern: the checked link of `{t.name}` failed:\n{res.stderr}"
    -- Every input the linker consumed (`--trace`: files, and archive members as `lib.a(member)`).
    let mut inputs : Array String := #[]
    for line in res.stdout.splitOn "\n" do
      if line.isEmpty || line.startsWith "removing unused section " || (line.splitOn ": ").length > 1 then
        continue
      let file := if line.endsWith ")" && !(← FilePath.pathExists line) then
        ((line.splitOn "(").dropLast |> "(".intercalate) else line
      unless inputs.contains file do inputs := inputs.push file
    let hashes ← sha256Files inputs
    let callerJson ← (cFiles.zip compiledAs).mapM fun ((m, o, cFile, _), name) => do
      return Lean.Json.mkObj [("module", encodeName m.name), ("object", o.toString),
        ("c", cFile.toString), ("compiledAs", name), ("sha256", ← sha256File o)]
    let link := Lean.Json.mkObj [("command", Lean.toJson (#[lean.cc.toString] ++ cmdArgs)),
      ("arguments", Lean.toJson (lakeArgs ++ diag)), ("lakeArguments", Lean.toJson lakeArgs),
      ("inputs", Lean.Json.arr <| (inputs.zip hashes).map fun (f, h) =>
        Lean.Json.mkObj [("path", f), ("sha256", h)]),
      ("callers", Lean.Json.arr callerJson), ("aggregates", Lean.Json.arr aggJson),
      ("scan", scan.toString), ("scanInventorySha256", ← sha256File (scan / "inventory.json"))]
    -- 7. The ELF checks.
    let request := Lean.Json.mkObj [("schema", "asm_extern.imagecheck-request"),
      ("version", (1 : Nat)), ("name", outName), ("target", t.identityJson),
      ("toolchain", toolchainJson lean),
      ("image", out.toString),
      ("map", (dir / "link.map").toString), ("linkerOutput", (dir / "link.out").toString),
      ("scan", scan.toString), ("libraryInventories", Lean.toJson libInvs),
      ("aggregates", Lean.Json.arr aggJson),
      ("flags", match flags with | some f => Lean.Json.str f.toString | none => .null),
      ("callers", Lean.Json.arr <| cFiles.map fun (m, o, cFile, _) =>
        Lean.Json.mkObj [("module", encodeName m.name), ("object", o.toString),
          ("c", cFile.toString)]),
      ("link", link), ("report", (dir / "image.json").toString)]
    IO.FS.writeFile (dir / "request.json") (request.pretty ++ "\n")
    proc { cmd := checker.toString, args := #[(dir / "request.json").toString] }
    return dir / "image.json"

/-- Image-check the given executables (`exe`) and shared libraries (`lib:shared`). -/
script asm_extern_imagecheck (args) do
  let ws ← getWorkspace
  if args.isEmpty then
    IO.eprintln "usage: lake run asm_extern_imagecheck TARGET…  (an executable, or LIB:shared)"
    return 2
  let mut failed := #[]
  for a in args do
    match resolveImageTarget ws a with
    | .error e => IO.eprintln e; failed := failed.push a
    | .ok t =>
      -- A record left by an earlier check of this target is removed first, so that a check that
      -- fails (at any step, including the build) leaves no image record or replay record behind.
      let dir := imageDir ws t
      if ← dir.pathExists then IO.FS.removeDirAll dir
      try
        let record ← runBuild (imageCheckJob t)
        IO.println s!"asm_extern_imagecheck: `{a}` is image-checked; the checked image and its \
          record are in {record.parent.getD "."}"
      catch e =>
        IO.eprintln s!"asm_extern_imagecheck: `{a}` is not image-checked: {e}"
        failed := failed.push a
  return if failed.isEmpty then 0 else 1

/-! ## Logical replay

`lake run asm_extern_replay [MODULE…]` re-runs kernel type checking on the dependency closure of
the certificates of the given modules, against the pinned trusted modules (`Init`, `Std`, `Lean`,
`IEEEFloat`, `X86Float`, `Kraken`, `LeanObjectModel`, `AsmExtern`), one process per module,
several at a time. The certificates are those the reader's inventory of the module's library lists
(the `asm_extern.read` facet, run afresh), not theorems selected by name, and the `.olean` files
replayed must be the ones the reader read. The pinned modules are loaded from the toolchain and
from Lake's build results of the modules of the `hardwarefloat`, `Kraken`, `lean_object_model` and
`asm_extern` packages (with Lake's artifact cache, files of the cache), not through `LEAN_PATH`.
Without arguments, it checks every
module of the root package that has been built, except those under `AsmExtern`, so run it after
`lake build`.
Each module's replay record is written to `.lake/build/asm_extern/replay/<module>.json`.

`lake run asm_extern_replay --image TARGET…` replays an image-checked image (after `lake run
asm_extern_imagecheck TARGET`): it requires the checked image to still have the digest of its image
record, and the inventory of the image check's reader run to still have its digest, and replays
every module with a routine in that inventory, with exactly the inventory's certificates and
against the `.olean` files that run read. It then writes `replay.json` beside the image record:
the image's ELF digest, the digests of the image record, the inventory and each replay record,
and the status `replay-checked`. See
`AsmExternTools/Replay.lean`.
-/

/-- The replay executable, `asm_extern_replay MODULE`, run by the script of the same name. -/
lean_exe asm_extern_replay_exe where
  exeName := "asm_extern_replay"
  root := `AsmExternTools.Replay

/-- The audit executable, `asm_extern_audit`, run by the script of the same name. -/
lean_exe asm_extern_audit_exe where
  exeName := "asm_extern_audit"
  root := `AsmExternTools.Audit

/-- The image mode of `asm_extern_replay`, for the image of `t`: the modules to replay with the
inventory, and a function writing the image's replay record from the per-module records. -/
def imageReplayPlan (ws : Workspace) (t : String) :
    IO (FilePath × FilePath × Array Lean.Name × (Array (Lean.Name × FilePath) → IO FilePath)) := do
  let fail {α} (m : String) : IO α := throw <| IO.userError s!"asm_extern_replay: `{t}`: {m}"
  let tgt ← match resolveImageTarget ws t with
    | .ok r => pure r
    | .error e => fail e
  let dir := imageDir ws tgt
  let recFile := dir / "image.json"
  unless ← recFile.pathExists do
    fail s!"no image record {recFile}; run `lake run asm_extern_imagecheck {t}` first"
  let parse (f : FilePath) : IO Lean.Json := do
    match Lean.Json.parse (← IO.FS.readFile f) with
    | .ok j => pure j
    | .error e => fail s!"{f} is not JSON: {e}"
  let ofE {α} (x : Except String α) : IO α := match x with
    | .ok a => pure a
    | .error e => fail s!"the image record: {e}"
  let recSha ← sha256File recFile
  let rec_ ← parse recFile
  let (image, imageSha, scan, invSha, routines) ← ofE do
    unless (← rec_.getObjValAs? String "schema") == "asm_extern.image" &&
      (← rec_.getObjValAs? Nat "version") == 1 &&
      (← rec_.getObjValAs? String "status") == "image-checked" do
      throw "not an image-checked record, version 1"
    -- The record is of this target, not of another whose name looks the same.
    let rt ← rec_.getObjVal? "target"
    let (kind, pkg, name) := tgt.identity
    unless (← rt.getObjValAs? String "kind") == kind && (← rt.getObjValAs? String "package") == pkg &&
        (← rt.getObjValAs? String "name") == name do
      throw s!"it is the record of another target ({rt.compress}), not of the {kind} `{name}` of \
        package `{pkg}`"
    -- The same toolchain as the image check's.
    let tc ← rec_.getObjVal? "toolchain"
    unless tc == toolchainJson ws.lakeEnv.lean do
      throw s!"it was checked with another toolchain ({tc.compress}) than this workspace's \
        ({(toolchainJson ws.lakeEnv.lean).compress})"
    let link ← rec_.getObjVal? "link"
    let rs := (← (← rec_.getObjVal? "routines").getArr?) ++
      (← (← rec_.getObjVal? "discarded").getArr?)
    let rs ← rs.mapM fun r => do
      return ((← r.getObjValAs? String "symbol" : String),
        (← r.getObjValAs? String "certificate" : String), (← r.getObjValAs? String "typeHash" : String))
    return ((← rec_.getObjValAs? String "image" : String), (← rec_.getObjValAs? String "sha256" : String),
      (← link.getObjValAs? String "scan" : String),
      (← link.getObjValAs? String "scanInventorySha256" : String), rs)
  unless (← sha256File image) == imageSha do
    fail s!"the image {image} no longer has the digest its image record lists"
  let invFile := FilePath.mk scan / "inventory.json"
  unless (← sha256File invFile) == invSha do
    fail s!"the inventory {invFile} no longer has the digest the image record lists"
  let inv ← parse invFile
  let invRoutines ← ofE do
    (← (← inv.getObjVal? "routines").getArr?).mapM fun r => do
      return ((← r.getObjValAs? String "symbol" : String),
        (← decodeName (← r.getObjVal? "certificate")).toString,
        (← r.getObjValAs? String "typeHash" : String), ← decodeName (← r.getObjVal? "module"))
  -- The image's routines, retained or discarded, are exactly the inventory's.
  let sort (a : Array (String × String × String)) := a.qsort (·.1 < ·.1)
  unless sort routines == sort (invRoutines.map fun (s, c, h, _) => (s, c, h)) do
    fail "the routines of the image record are not those of its inventory"
  let mods := invRoutines.foldl (init := #[]) fun acc (_, _, _, m) =>
    if acc.contains m then acc else acc.push m
  let finish (records : Array (Lean.Name × FilePath)) : IO FilePath := do
    let mut ms := #[]
    for (m, f) in records do
      -- Each module was replayed with the image check's toolchain.
      let r ← parse f
      let tc := (r.getObjVal? "toolchain").toOption.getD .null
      unless (tc.getObjValAs? String "githash").toOption == some ws.lakeEnv.lean.githash &&
          (tc.getObjValAs? String "sysroot").toOption == some ws.lakeEnv.lean.sysroot.toString do
        fail s!"the replay record {f} is of another toolchain ({tc.compress})"
      ms := ms.push <| Lean.Json.mkObj [("module", encodeName m), ("record", f.toString),
        ("sha256", ← sha256File f)]
    let out := dir / "replay.json"
    let j := Lean.Json.mkObj [("schema", "asm_extern.image-replay"), ("version", (1 : Nat)),
      ("name", t), ("target", tgt.identityJson), ("toolchain", toolchainJson ws.lakeEnv.lean),
      ("image", image), ("sha256", imageSha),
      ("imageRecord", Lean.Json.mkObj [("path", recFile.toString), ("sha256", recSha)]),
      ("inventory", Lean.Json.mkObj [("path", invFile.toString), ("sha256", invSha)]),
      ("modules", Lean.Json.arr ms), ("status", "replay-checked")]
    IO.FS.writeFile out (j.pretty ++ "\n")
    return out
  return (dir, invFile, mods, finish)

/-- The package `name` that `owner` requires, found through its dependency edge (not by name in
the workspace), and checked to be the pinned one: not the root package, a git checkout of its own
(or the directory of it that the manifest's `subDir` names) at the revision that `asm_extern`'s `lake-manifest.json` (`pkg`) pins, with no change to a
tracked file. (Lake resolves a dependency to any package of the workspace with its name,
`Lake.Load.Resolve`, so a root package named `Kraken` would otherwise be taken as the base.) -/
def pinnedDep (ws : Workspace) (pkg owner : Package) (name : Lean.Name) : IO Package := do
  let fail {α} (m : String) : IO α := throw <| IO.userError s!"asm_extern_replay: {m}"
  let deps := owner.depIdxs.filterMap (ws.packages[·]?)
  let some dep := deps.find? (·.baseName == name)
    | fail s!"the package `{owner.baseName}` has no dependency `{name}` in this workspace"
  if (← IO.FS.realPath dep.dir) == (← IO.FS.realPath ws.root.dir) then
    fail s!"the dependency `{name}` of `{owner.baseName}` resolves to the root package \
      ({ws.root.dir}), not to the pinned `{name}`"
  let manifest ← match Lean.Json.parse (← IO.FS.readFile (pkg.dir / "lake-manifest.json")) with
    | .ok j => pure j
    | .error e => fail s!"cannot read the manifest of `asm_extern`: {e}"
  let pinned : Except String (String × Option String) := do
    let ps ← (← manifest.getObjVal? "packages").getArr?
    let some e := ps.find? (fun e => (e.getObjValAs? String "name").toOption == some name.toString)
      | throw s!"no entry for `{name}`"
    return (← e.getObjValAs? String "rev", (e.getObjValAs? String "subDir").toOption)
  let (rev, subDir) ← match pinned with
    | .ok r => pure r
    | .error e => fail s!"the manifest of `asm_extern`: {e}"
  let git (args : Array String) : IO String := do
    let out ← IO.Process.output { cmd := "git", args := #["-C", dep.dir.toString] ++ args }
    unless out.exitCode == 0 do
      fail s!"`git {" ".intercalate args.toList}` failed in {dep.dir}: {out.stderr}"
    return out.stdout.trimAscii.toString
  let top ← git #["rev-parse", "--show-toplevel"]
  let top := match subDir with
    | some d => FilePath.mk top / d
    | none => FilePath.mk top
  unless (← IO.FS.realPath top) == (← IO.FS.realPath dep.dir) do
    fail s!"the dependency `{name}` ({dep.dir}) is not a git checkout of its own"
  let head ← git #["rev-parse", "HEAD"]
  unless head == rev do
    fail s!"the dependency `{name}` ({dep.dir}) is at {head}, but `asm_extern` pins {rev}"
  let status ← git #["status", "--porcelain", "--untracked-files=no"]
  unless status.isEmpty do
    fail s!"the dependency `{name}` ({dep.dir}) has changes to tracked files:\n{status}"
  return dep

/-- The pinned `Kraken` that `asm_extern` requires. -/
def pinnedKraken (ws : Workspace) (pkg : Package) : IO Package := pinnedDep ws pkg pkg `Kraken

/-- The pinned `hardwarefloat` (the package of `kim-em/lean-hardware-float`) that `Kraken`
requires: `Kraken.X64.Semantics` imports its `X86Float` modules, which import its `IEEEFloat`
ones. -/
def pinnedHardwareFloat (ws : Workspace) (pkg kraken : Package) : IO Package :=
  pinnedDep ws pkg kraken `hardwarefloat

/-- The modules `roots` and every module they import, each once. -/
def importClosure (roots : Array Module) : FetchM (Array Module) := do
  let mut seen : Lean.NameSet := {}
  let mut mods := #[]
  for r in roots do
    for m in #[r] ++ (← (← r.transImports.fetch).await) do
      unless seen.contains m.name do
        seen := seen.insert m.name
        mods := mods.push m
  return mods

/-- Write `file`, a module parts file (`asm_extern.module-parts`, version 1): for each of `mods`,
the `.olean` parts of its build result. The replay (`--base`) and the audit (`--parts`) import
these modules from exactly these files, not through the search path; with Lake's artifact cache,
they are files of the cache, not of the packages' build directories. -/
def modulePartsJob (mods : Array Module) (file : FilePath) : FetchM (Job FilePath) := do
  let jobs ← mods.mapM fun m => return (← m.elabArts.fetch).map (sync := true) (m, ·)
  (Job.collectArray jobs).mapM fun arts => do
    let entries ← arts.mapM fun (m, a) => do
      return Lean.Json.mkObj [("module", encodeName m.name), ("parts", .arr (← partsOf m a))]
    IO.FS.createDirAll (file.parent.getD ".")
    -- Written whole, then moved into place, so that a concurrent reader never sees a partial file.
    let tmp := file.addExtension s!"tmp{← IO.Process.getPID}"
    IO.FS.writeFile tmp <| (Lean.Json.mkObj [("schema", "asm_extern.module-parts"),
      ("version", (1 : Nat)), ("modules", .arr entries)]).pretty ++ "\n"
    IO.FS.rename tmp file
    return file

/-- The pinned `lean_object_model` (the library `LeanObjectModel` of `kim-em/lean-object-model`)
that `asm_extern` requires: the model of Lean objects that `AsmExtern` states
object arguments in. -/
def pinnedLeanObjectModel (ws : Workspace) (pkg : Package) : IO Package :=
  pinnedDep ws pkg pkg `lean_object_model

/-- Replay the certificates of the given modules (default: every built module of the root
package), or of the given image-checked images (`--image`), against the pinned modules, one
process per module, in parallel. -/
script asm_extern_replay (args) do
  let ws ← getWorkspace
  let pkg ← findAsmPackage ws
  let some exe := pkg.findLeanExe? `asm_extern_replay_exe
    | error "asm_extern_replay: the package `asm_extern` has no `asm_extern_replay` executable"
  -- The pinned Kraken, checked before anything is built.
  let kraken ← pinnedKraken ws pkg
  let hardwarefloat ← pinnedHardwareFloat ws pkg kraken
  let leanObjectModel ← pinnedLeanObjectModel ws pkg
  let images := if args.head? == some "--image" then args.tail else []
  if args.head? == some "--image" && images.isEmpty then
    IO.eprintln "usage: lake run asm_extern_replay [MODULE…] | --image TARGET…"
    return 2
  -- The modules, each with the inventory it is replayed against, and per image, how to finish.
  let mut jobs : Array (Lean.Name × FilePath × FilePath) := #[]
  let mut finishers := #[]
  let mut libMods := #[]
  if images.isEmpty then
    let mods ← if args.isEmpty then do
        -- Every module of the root package that has been built (other than `AsmExtern`): those
        -- with an `.ilean` in the build directory, which Lake writes there for every built module
        -- (with its artifact cache, the `.olean` parts of a module restored from the cache are
        -- the cache's files, and need not be in the build directory).
        let dir := ws.root.leanLibDir
        let files ← if ← dir.pathExists then dir.walkDir else pure #[]
        let mut mods := #[]
        for f in files do
          unless f.extension == some "ilean" do continue
          let some rel := (f.withExtension "").toString.dropPrefix? (dir.toString ++ "/") | continue
          let m := (rel.toString.splitOn "/").foldl Lean.Name.str .anonymous
          if (`AsmExtern).isPrefixOf m then continue
          let some mod := ws.findModule? m | continue
          unless mod.pkg.baseName == ws.root.baseName && (← mod.leanFile.pathExists) do continue
          mods := mods.push m
        pure (mods.qsort (·.toString < ·.toString))
      else pure (args.map String.toName).toArray
    for m in mods do
      let some mod := ws.findModule? m | error s!"asm_extern_replay: unknown module `{m}`"
      libMods := libMods.push mod
  else
    for t in images do
      let (dir, inv, mods, finish) ← imageReplayPlan ws t
      for m in mods do
        jobs := jobs.push (m, inv, dir / "replay" / s!"{m}.json")
      finishers := finishers.push (t, dir, mods, finish)
  let mut targets := #[]
  for m in jobs.map (·.1) do
    let some mod := ws.findModule? m | error s!"asm_extern_replay: unknown module `{m}`"
    targets := targets.push mod
  -- The roots of the pinned modules, of the pinned packages (not found by name in the workspace).
  let some krakenRoot := kraken.findModule? `Kraken
    | error s!"asm_extern_replay: the pinned `Kraken` ({kraken.dir}) has no module `Kraken`"
  let some asmRoot := pkg.findModule? `AsmExtern
    | error s!"asm_extern_replay: `asm_extern` ({pkg.dir}) has no module `AsmExtern`"
  let some coreRoot := leanObjectModel.findModule? `LeanObjectModel
    | error s!"asm_extern_replay: the pinned `lean_object_model` ({leanObjectModel.dir}) has no \
        module `LeanObjectModel`"
  let pinnedPkgs := #[hardwarefloat, kraken, leanObjectModel, pkg]
  -- The pinned modules are loaded from the toolchain and exactly the parts of this file (Lake's
  -- build results, which with its artifact cache are files of the cache), not through `LEAN_PATH`.
  let baseFile := ws.root.buildDir / "asm_extern" / "replay" / "base.json"
  let (exeFile, invs, _) ← runBuild (cfg := { verbosity := .quiet }) do
    let exeJob ← exe.fetch
    let artJobs ← (targets ++ libMods).mapM (·.elabArts.fetch)
    -- The inventory of each module's library, run afresh.
    let invJobs ← libMods.mapM fun m => (m.lib.facet `asm_extern.read).fetch
    -- The pinned modules outside the toolchain: the roots and every module they import, each of
    -- a pinned package.
    let pinnedMods ← importClosure #[krakenRoot, coreRoot, asmRoot]
    for m in pinnedMods do
      unless pinnedPkgs.contains m.pkg do
        error s!"asm_extern_replay: the pinned module `{m.name}` is of the package \
          `{m.pkg.baseName}` ({m.pkg.dir}), not of `hardwarefloat`, `Kraken`, \
          `lean_object_model` or `asm_extern`"
    let baseJob ← modulePartsJob pinnedMods baseFile
    return exeJob.mix (Job.mixArray artJobs)
      |>.zipWith (fun _ (invs, base) => (exe.file, invs, base))
        ((Job.collectArray invJobs).zipWith (·, ·) baseJob)
  for (m, inv) in libMods.zip invs do
    jobs := jobs.push (m.name, inv, ws.root.buildDir / "asm_extern" / "replay" / s!"{m.name}.json")
  let base := #["--base", baseFile.toString]
  let sysroot := ws.lakeEnv.lean.sysroot
  let env ← getAugmentedEnv
  let mut failed := #[]
  -- Each record is written to a staged file first, and all are published together only when
  -- every module has passed, so that a failed run leaves the earlier records (and the
  -- `replay.json` that lists their digests) as they were.
  let staged (record : FilePath) : FilePath := record.toString ++ ".staged"
  -- A module named twice is replayed once (both would write the same record).
  jobs := jobs.foldl (init := #[]) fun acc j =>
    if acc.any (·.2.2 == j.2.2) then acc else acc.push j
  let mut cmds := #[]
  for (m, inv, record) in jobs do
    if ← (staged record).pathExists then IO.FS.removeFile (staged record)
    -- The target's `.olean` parts: exactly those of the reader request beside the inventory,
    -- which are Lake's build results (not re-resolved through `LEAN_PATH`).
    let parts := inv.parent.getD "." / "request.json"
    let partsArgs := if ← parts.pathExists then #["--parts", parts.toString] else #[]
    let args := #["--sysroot", sysroot.toString] ++ base ++
      #["--inventory", inv.toString] ++ partsArgs ++
      #["--record", (staged record).toString, m.toString]
    cmds := cmds.push { cmd := exeFile.toString, args, env }
  -- The processes are independent (each writes only its own staged record), so they run in
  -- parallel: one per processor, and one per 4 GiB of available memory (`availableMemory`; a
  -- replay process holds the toolchain's modules twice, in the base and in the target).
  let n := min (← processors) (max 1 ((← availableMemory) / (4 * 1024 * 1024 * 1024)))
  -- The outputs are printed in the order of the modules, each as one block.
  for ((m, _, _), out) in jobs.zip (← runPool n cmds) do
    match out with
    | .ok out =>
      IO.print out.stdout
      IO.eprint out.stderr
      unless out.exitCode == 0 do failed := failed.push m
    | .error e =>
      IO.eprintln s!"asm_extern_replay: {m}: could not run the replay: {e}"
      failed := failed.push m
  unless failed.isEmpty do
    IO.eprintln s!"asm_extern_replay: replay failed for {failed.toList}; no record was changed"
    for (_, _, record) in jobs do
      if ← (staged record).pathExists then IO.FS.removeFile (staged record)
    return 1
  for (_, dir, _, _) in finishers do
    if ← (dir / "replay.json").pathExists then IO.FS.removeFile (dir / "replay.json")
  for (_, _, record) in jobs do
    IO.FS.rename (staged record) record
  for (t, dir, mods, finish) in finishers do
    let out ← finish (mods.map fun m => (m, dir / "replay" / s!"{m}.json"))
    IO.println s!"asm_extern_replay: `{t}` is replay-checked: {mods.size} module(s) with routines \
      replayed against the pinned modules, with the image's inventory; the record is {out}"
  IO.println s!"asm_extern_replay: {jobs.size} module(s) replayed"
  return 0

/-- The modules that a module parts file names (`asm_extern.module-parts`, see
`modulePartsJob`). -/
def modulePartsNames (file : FilePath) : IO (Array Lean.Name) := do
  let j ← IO.ofExcept <| Lean.Json.parse (← IO.FS.readFile file)
  let names : Except String (Array Lean.Name) := do
    unless (← j.getObjValAs? String "schema") == "asm_extern.module-parts" do
      throw "not a module parts file"
    (← (← j.getObjVal? "modules").getArr?).mapM fun m => do
      (← (← m.getObjVal? "module").getArr?).foldlM (init := .anonymous) fun n c => do
        match c with
        | .str s => pure (n.str s)
        | _ =>
          let some k := (← c.getObjValAs? String "num").toNat? | throw "bad name component"
          pure (n.num k)
  IO.ofExcept (names.mapError (s!"asm_extern_audit: {file}: " ++ ·))

/-- The axiom and override audit of `scripts/audit.sh` (`AsmExternTools/Audit.lean`):

```
lake run asm_extern_audit [--parts FILE]… [--require-certificates] (--library M | --module M)…
```

builds the given modules, and runs `asm_extern_audit` on them with the parts of the build results
of these modules and of every module they import (a module parts file in
`.lake/build/asm_extern/audit/`, one per run): it imports them from exactly those files (with
Lake's artifact cache, files of the cache), and only the toolchain's modules through the search
path. A module that is not one of the workspace's (a fixture of `tests/audit/run.sh`) is not
built: its parts, and those of its imports that are not audited with it, must be in a module parts
file given by `--parts`. -/
script asm_extern_audit (args) do
  let ws ← getWorkspace
  let pkg ← findAsmPackage ws
  let some exe := pkg.findLeanExe? `asm_extern_audit_exe
    | error "asm_extern_audit: the package `asm_extern` has no `asm_extern_audit` executable"
  let usage := "usage: lake run asm_extern_audit [--parts FILE]… [--require-certificates] \
    (--library MODULE | --module MODULE)…"
  let mut given : Lean.NameSet := {}
  let mut names := #[]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--parts" :: f :: r =>
      given := (← modulePartsNames f).foldl (·.insert ·) given
      rest := r
    | "--library" :: m :: r | "--module" :: m :: r => names := names.push m.toName; rest := r
    | "--require-certificates" :: r => rest := r
    | _ => IO.eprintln usage; return 2
  let mut roots := #[]
  for m in names do
    if given.contains m then continue
    let some mod := ws.findTargetModule? m | error s!"asm_extern_audit: unknown module `{m}`"
    roots := roots.push mod
  -- One file per run, since audits of other modules may run at the same time (tests/audit/run.sh).
  let pid ← IO.Process.getPID
  let partsFile := ws.root.buildDir / "asm_extern" / "audit" / s!"parts-{pid}.json"
  let exeFile ← runBuild (cfg := { verbosity := .quiet }) do
    let exeJob ← exe.fetch
    let partsJob ← modulePartsJob (← importClosure roots) partsFile
    return exeJob.mix partsJob |>.map fun _ => exe.file
  let exeArgs := #["--sysroot", ws.lakeEnv.lean.sysroot.toString, "--parts", partsFile.toString]
    ++ args.toArray
  let child ← IO.Process.spawn { cmd := exeFile.toString, args := exeArgs }
  let code ← child.wait
  IO.FS.removeFile partsFile
  return code

/-! ## Tests: proved examples, `#guard_msgs` rejection tests, and an executable that runs them -/

/-- The `include_asm` sources of the tests: a change to any of them rebuilds the test modules. -/
input_dir asm_test_sources where
  path := "tests/AsmExternTests"
  filter := .extension (.mem #["s", "S"])

@[default_target] lean_lib AsmExternTests where
  srcDir := "tests"
  globs := #[.submodules `AsmExternTests]
  needs := #[asm_test_sources]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

@[default_target] lean_exe asm_extern_demo where
  srcDir := "tests"
  root := `AsmExternTests.Main
  -- As in the library `AsmExternTests`, so that the root module has the same trace there and here
  -- and `lake test` after `lake build` does not build it again.
  needs := #[asm_test_sources]

/-! ## The differential test (`AsmExternDifftest`)

`lake exe asm_extern_difftest` calls every routine of the test modules and the examples through a
trampoline that puts garbage in the unused argument bits and canaries in the callee-saved
registers, and compares each result with the routine's compiled prototype. The command
`asm_extern_difftest_main` (`AsmExternDifftest.Generate`) generates the harness from the
manifests of the environment; the library links the trampoline into every executable that
imports it. -/

/-- The difftest's trampoline and probe, compiled by the toolchain's C compiler. -/
target difftest_trampoline pkg : FilePath := do
  let src ← inputTextFile <| pkg.dir / "AsmExternDifftest" / "trampoline.c"
  let lean ← getLeanInstall
  buildO (pkg.buildDir / "difftest" / "trampoline.o") src
    (#["-I", lean.includeDir.toString] ++ lean.ccFlags) #["-O2", "-Wall", "-Werror"] lean.cc

lean_lib AsmExternDifftest where
  roots := #[`AsmExternDifftest.Runtime, `AsmExternDifftest.Generate]
  moreLinkObjs := #[difftest_trampoline]

@[default_target] lean_exe asm_extern_difftest where
  root := `AsmExternDifftest.Main

/-! ## Example 2: SipHash-1-3 from clang's output (`examples/SipHash/README.md`) -/

/-- The `include_asm` source of the SipHash example. -/
input_dir siphash_sources where
  path := "examples/SipHash"
  filter := .extension (.mem #["s", "S"])

@[default_target] lean_lib SipHash where
  srcDir := "examples/SipHash"
  roots := #[`SipHash]
  globs := #[.one `SipHash]
  needs := #[siphash_sources]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- `lake exe siphash_demo`: the test vectors, a comparison with the Lean prototype, timings. -/
@[default_target] lean_exe siphash_demo where
  srcDir := "examples/SipHash"
  root := `SipHashDemo

/-! ## Example 4: FNV-1a over a borrowed `ByteArray` (`examples/FNV1a/README.md`) -/

@[default_target] lean_lib FNV1a where
  srcDir := "examples/FNV1a"
  roots := #[`FNV1a]
  globs := #[.one `FNV1a]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- `lake exe fnv1a_demo`: the test vectors, a comparison with the Lean prototype on arrays from
both allocators, timings. -/
@[default_target] lean_exe fnv1a_demo where
  srcDir := "examples/FNV1a"
  root := `FNV1aDemo

/-! ## A UTF-8 decoder and hash, proved from its blocks (`examples/Utf8Hash`) -/

@[default_target] lean_lib Utf8Hash where
  srcDir := "examples/Utf8Hash"
  roots := #[`Utf8Hash]
  globs := #[.andSubmodules `Utf8Hash]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-! ## The first difference of two `ByteArray`s, with SSE2 (`examples/Mismatch`) -/

/-- The `include_asm` source of the mismatch example. -/
input_dir mismatch_sources where
  path := "examples/Mismatch"
  filter := .extension (.mem #["s", "S"])

@[default_target] lean_lib Mismatch where
  srcDir := "examples/Mismatch"
  roots := #[`Mismatch]
  globs := #[.one `Mismatch]
  needs := #[mismatch_sources]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

/-- `lake exe mismatch_demo`: a comparison with the Lean prototype on random arrays, timings. -/
@[default_target] lean_exe mismatch_demo where
  srcDir := "examples/Mismatch"
  root := `MismatchDemo

/-! ## Example 3 (`Challenge/README.md`)

Example 3 needs Mathlib, which this package does not require, so all of it (the frozen contracts,
the setup files, the fixture, `challenge_main` and the checker `lake exe check`) is the separate
package `Challenge/lakefile.lean`. -/
