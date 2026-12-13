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
    if entries.isEmpty then
      let sFile := dir / "empty.S"
      IO.FS.writeFile sFile ".section .note.GNU-stack,\"\",@progbits\n"
      compileO oFile sFile
    else
      unless System.Platform.target.startsWith "x86_64" && System.Platform.target.contains "linux" do
        error s!"asm_extern: {mod.name} has x86-64 assembly, but the target is {System.Platform.target}"
      let mut objs := #[]
      for (sym, src) in entries do
        let sFile := dir / s!"{sym}.S"
        IO.FS.writeFile sFile src
        let o := dir / s!"{sym}.o"
        compileO o sFile
        objs := objs.push o.toString
      proc { cmd := "ld", args := #["-r", "-o", oFile.toString] ++ objs }

/-! ## Tests: proved examples, `#guard_msgs` rejection tests, and an executable that runs them -/

@[default_target] lean_lib AsmExternalTests where
  srcDir := "tests"
  globs := #[.submodules `AsmExternalTests]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

@[default_target] lean_exe asm_extern_demo where
  srcDir := "tests"
  root := `AsmExternalTests.Main
