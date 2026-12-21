/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual
import Manual.Imports
import Manual.FileListing

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Manual.FileListing

-- The longest lines are proofs copied from the tests.
set_option verso.code.warnLineLength 100

#doc (Manual) "Quick start" =>
%%%
tag := "quickstart"
file := "quick-start"
%%%

This chapter builds a small package, `MyLib`, with one verified routine: a 64-bit exclusive or.
Its two Lean files are taken from
[`tests/downstream`](https://github.com/kim-em/asm_extern/tree/main/tests/downstream), a complete
example package that CI builds and runs on every change.

# What you need

 * x86-64 Linux.
 * The Lean toolchain `leanprover/lean4:v4.38.0-rc2`, installed with `elan`; `lake new` below writes
   it to your `lean-toolchain` file.
 * GNU `as` and `ld` (binutils) on your `PATH`.
 * `llvm-objdump` and `llvm-readobj` from LLVM 15 on your `PATH`. The object check refuses other
   versions. On Ubuntu 24.04, `apt install llvm-15` and put `/usr/lib/llvm-15/bin` first on
   `PATH`.

# Creating the package

```
lake +leanprover/lean4:v4.38.0-rc2 new my_package .lean
cd my_package
```

This creates a package with the toolchain in `lean-toolchain`, a `lakefile.lean`, a `Main.lean`
and a library `MyPackage`. The next sections replace `lakefile.lean` and `Main.lean`;
`MyPackage.lean` and the directory `MyPackage/` are not used, and can be deleted.

# The lakefile

Replace `lakefile.lean` with the following, which adds the dependency, declares the facet's data
type, and adds the facet to the library's native facets:

```fileListing "lakefile.lean"
import Lake
open Lake DSL System

package my_package

require asm_extern from git "https://github.com/kim-em/asm_extern" @ "v1.0.5"

module_data asm_extern.o : FilePath

lean_lib MyLib where
  globs := #[.submodules `MyLib]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]

@[default_target] lean_exe my_exe where
  root := `Main
```

The `asm_extern.o` facet assembles the routines that `@[asm_extern]` recorded, checks each object
file against the proved program, and links the result into every executable that imports the
module.
Every module of a library with this facet must build; `globs` makes the library's modules the
files under `MyLib/`.

Both the `module_data` line and the `nativeFacets` override are needed. Lake links into an
executable the native facets of each library its modules belong to, and a dependency cannot add
a facet to your library; `module_data` gives the facet's name its type in your lakefile, which
cannot import code from `asm_extern`.
If a library with routines omits the facet, linking an executable that calls them from another
module fails before the linker runs, with an error that names the library and gives the lines to add.

The release tag `v1.0.5` goes with the toolchain `leanprover/lean4:v4.38.0-rc2`. To move to a later
release, change the tag and your `lean-toolchain` together, then run `lake update`.

Then run `lake update` to fetch `asm_extern` and Kraken.

# The routine

```lean -show
namespace Manual.QuickStart
```

Create `MyLib/Xor.lean`:

```leanFile "tests/downstream/MyLib/Xor.lean" (name := "MyLib/Xor.lean")
open Kraken.X64 AsmExtern

namespace MyLib

/-- Exclusive or: the prototype, which says what `myXor` computes. -/
def myXor.prototype (a b : UInt64) : UInt64 := a ^^^ b

/-- The assembly. -/
def myXor.prog : Program := ⸨prog|
xor_entry:
  movq %rdi, %rax
  xorq %rsi, %rax
  ret⸩

/-- The procedure at `xor_entry` implements the prototype. -/
theorem myXor.spec : Implements myXor.prog "xor_entry" myXor.prototype := by asm_exec

/-- Exclusive or, running the assembly above. -/
@[asm_extern myXor.spec] def myXor := myXor.prototype

end MyLib
```

The file has the four declarations of the {ref "intro"}[first example]:
the prototype {name MyLib.myXor.prototype}`myXor.prototype` says what {name MyLib.myXor}`myXor`
means; {name MyLib.myXor.prog}`myXor.prog` is the program, AT&T-syntax assembly parsed into a Kraken
{name}`Program`; the theorem {name MyLib.myXor.spec}`myXor.spec` says that the procedure at label
`xor_entry` implements the prototype; and the attribute defines {name MyLib.myXor}`myXor` as the
prototype and binds the assembly as its compiled code.
{tactic}`asm_exec` runs the program symbolically, proves the calling convention, and closes the
remaining equation `rax = a ^^^ b`. {ref "specs"}[Writing specs and proofs] shows what it does
step by step.

Then replace `Main.lean` with one that calls it:

```leanFile "tests/downstream/Main.lean" (name := "Main.lean")
def main : IO Unit :=
  IO.println s!"{MyLib.myXor 0xF0 0xFF}"   -- prints 15
```

```lean -show
end Manual.QuickStart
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

To keep the assembly in a `.s` file next to the Lean file, put it in `MyLib/Xor.s`:

```
xor_entry:
  movq %rdi, %rax
  xorq %rsi, %rax
  ret
```

Then write `def myXor.prog : Program := include_asm "Xor.s"` instead, and make every module of
the library depend on the directory of assembly files, so that editing a `.s` file rebuilds what
uses it:

```fileListing "lakefile.lean"
input_dir asm_sources where
  path := "MyLib"
  filter := .extension (.mem #["s", "S"])

lean_lib MyLib where
  globs := #[.submodules `MyLib]
  needs := #[asm_sources]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]
```

{ref "include-asm"}[`include_asm` versus inline assembly] says what the file may contain.

# The command form
%%%
tag := "asm-extern-def"
%%%

```lean -show
namespace Manual.QuickStart.Command
open Kraken.X64 AsmExtern
```

`asm_extern def` writes the four declarations of a routine in one command:

```lean
asm_extern def addThree (x : UInt64) : UInt64 := x + 3
  implemented_by ⸨prog|
add_three:
  leaq 3(%rdi), %rax
  ret⸩ at "add_three"
  proof by asm_exec
```

It adds {name}`addThree.prototype`, defined by the body; {name}`addThree.prog`, the program; the
theorem {name}`addThree.spec`, proved by the term after `proof`; and {name}`addThree`, defined as
{name}`addThree.prototype` and marked `@[asm_extern addThree.spec]`:

```lean
example : addThree.prototype = fun x => x + 3 := rfl
example : Implements addThree.prog "add_three" addThree.prototype := addThree.spec
```

The program may be any term of type {name}`Program`, such as `include_asm "f.s"`. If it is a name,
the command uses it as it is and adds no {name}`addThree.prog`, so that lemmas about the named program
apply to the spec's goal; a long proof with lemmas of its own is easier to write that way.

The statement is {name}`Implements`, with the signature's number of stack argument words. The
option `(stack := d)` after the entry label sets the stack budget, for a routine that uses its
stack reservation. {ref "specs"}[Writing specs and proofs] explains the statement.

The doc comment and attributes go to {name}`addThree`, the visibility (`private`) to all four
declarations. Nothing is checked by the command itself: the attribute checks everything it checks
for the four declarations written out, and its errors are reported on `asm_extern def addThree`.

```lean -show
end Manual.QuickStart.Command
```
