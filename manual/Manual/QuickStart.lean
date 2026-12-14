/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual
import Manual.Imports

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

-- The longest lines are proofs copied from the tests.
set_option verso.code.warnLineLength 100

#doc (Manual) "Quick start" =>
%%%
tag := "quickstart"
file := "quick-start"
%%%

This chapter builds a small package, `MyLib`, with one verified routine: a 64-bit exclusive or.
It follows [`tests/downstream`](https://github.com/kim-em/asm_external/tree/main/tests/downstream),
a complete example package that CI builds and runs on every change.

# What you need

 * x86-64 Linux.
 * The Lean toolchain `leanprover/lean4:v4.37.0-rc2` (put it in your `lean-toolchain` file).
 * GNU `as` and `ld` (binutils) on your `PATH`.
 * `llvm-objdump` and `llvm-readobj` from LLVM 15 on your `PATH`. The object check refuses other
   versions. On Ubuntu 24.04, `apt install llvm-15` and put `/usr/lib/llvm-15/bin` first on
   `PATH`.

# The lakefile

Add the dependency, declare the facet's data type, and add the facet to your library's native
facets:

```
import Lake
open Lake DSL System

package my_package

require asm_external from git "https://github.com/kim-em/asm_external" @ "main"

module_data asm_extern.o : FilePath

lean_lib MyLib where
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

@[default_target] lean_exe my_exe where
  root := `Main
```

The `asm_extern.o` facet assembles the routines that `@[asm_extern]` recorded, checks each object
file against the proved program, and links the result into every executable that imports the
module.
Every module of a library with this facet must build.

Then run `lake update` to fetch `asm_external` and Kraken.

# The routine

Create `MyLib/Xor.lean`:

```
module

public import AsmExternal

open Kraken.X64 AsmExternal

public section

namespace MyLib

/-- Exclusive or, running the assembly below. -/
asm_extern def myXor (a b : UInt64) : UInt64 := a ^^^ b
  implemented_by ⸨prog|
xor_entry:
  movq %rdi, %rax
  xorq %rsi, %rax
  ret⸩ at "xor_entry"
  proof by asm_vcgen

end MyLib
```

The command has three parts: the definition (`a ^^^ b`, what `myXor` means), the program
(AT&T-syntax assembly, parsed into a Kraken `Program`) with the label it is entered at, and the
proof that the procedure at that label implements the definition.
`asm_vcgen` runs the program symbolically, proves the calling convention, and closes the
remaining equation `rax = a ^^^ b`. {ref "specs"}[The next chapter] shows what it does step by
step, and what the command adds: `myXor.prototype`, `myXor.prog`, the theorem `myXor.spec`, and
`myXor` itself, marked `@[asm_extern myXor.spec]`.
The same four declarations can be written out by hand:

```lean -show
namespace Manual.QuickStart
open Kraken.X64 AsmExternal
```

```lean
def xor_prototype (a b : UInt64) : UInt64 := a ^^^ b

def xorProg : Program := ⸨prog|
xor_entry:
  movq %rdi, %rax
  xorq %rsi, %rax
  ret⸩

theorem xor_spec : Implements xorProg "xor_entry" xor_prototype := by asm_vcgen

@[asm_extern xor_spec] def myXor := xor_prototype
```

```lean -show
end Manual.QuickStart
```

Then create a `Main.lean` that calls it:

```
import MyLib.Xor

def main : IO Unit :=
  IO.println s!"{MyLib.myXor 0xF0 0xFF}"   -- prints 15
```

# Build and run

```
lake build          # elaborate, check the proof, assemble and check the object
lake exe my_exe     # prints 15
```

If the proof is wrong, `lake build` stops at the theorem.
If the theorem does not match the declaration, or the program is outside the supported subset,
`@[asm_extern]` explains why and refuses it.

`lake build` produces an _object-checked_ build. For the full guarantee, check the linked
executable, replay the proofs, and run the checked copy:

```
lake run asm_extern_imagecheck my_exe
lake run asm_extern_replay --image my_exe
.lake/build/asm_extern/image/exe/my_package/my_exe/elf/my_exe
```

{ref "trust"}[What is checked, and what you trust] explains what each of these adds.

# Assembly in a separate file

To keep the assembly in a `.s` file next to the Lean file, write
`def xorProg : Program := include_asm "Xor.s"` instead, and make every module of the library
depend on the directory of assembly files, so that editing a `.s` file rebuilds what uses it:

```
input_dir asm_sources where
  path := "MyLib"
  filter := .extension (.mem #["s", "S"])

lean_lib MyLib where
  needs := #[asm_sources]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]
```

{ref "include-asm"}[`include_asm` versus inline assembly] says what the file may contain.
