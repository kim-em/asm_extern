# asm_external: verified assembly behind Lean's `@[extern]`

Lean's `@[extern "sym"]` replaces a definition's compiled code with a foreign symbol, and nothing
checks that the two agree. `asm_external` provides a checked replacement: write the function in
x86-64 assembly, prove with [Kraken](https://github.com/AeneasVerif/kraken) that the assembly
computes the Lean definition, and compiled code calls the assembly.

```lean
def double_prototype (x : UInt64) : UInt64 := x + x

def prog : Program := ⸨prog|
double:
  leaq (%rdi,%rdi), %rax
  ret⸩

theorem double_spec : AsmExternal.Implements prog "double" double_prototype := by
  ...

@[asm_extern double_spec] def double := double_prototype
```

The kernel and every proof see `double = double_prototype`. The compiled program calls the two
instructions above. `@[asm_extern]` refuses to do this unless `double_spec` proves, against Kraken's
x86-64 semantics, that those instructions compute `double_prototype` under the System V calling
convention. The full example, with its proof, is
[`tests/AsmExternalTests/Double.lean`](tests/AsmExternalTests/Double.lean).

## Status

Pre-release. This is a port of a working prototype to Lean `v4.37.0-rc2`; the soundness hardening,
proof automation and documentation described in [PLAN.md](PLAN.md) are still to come. Progress is
tracked in [STATUS.md](STATUS.md), and branch dependencies in [DEPENDENCIES.md](DEPENDENCIES.md).

The guarantee above is weaker today than the one PLAN.md describes. The specification statement
itself is bounded and non-vacuous in Kraken's model: the stack budget is part of `Implements`
(`Implements (stack := d) prog entry f`, with `d ≤ 128`, the red zone), and
`AsmExternal.Implements.exists_run` shows that, given a well-formed layout of the program, a proof
of `Implements` yields an actual run of the model from a state satisfying the call precondition to
the postcondition. This is a statement about the model only: the linked code is still produced as
described below, so it adds no claim about the native code. Known limitations, which milestone 1
closes:
- **Non-standard axioms only warn.** A spec may depend on axioms beyond `propext`,
  `Classical.choice` and `Quot.sound` (including those created by native evaluation); the attribute
  reports them as a warning, not an error.
- **No well-formed layout is constructed yet.** `Implements` quantifies over every well-formed
  layout of the program. A program with no such layout (for example, one that defines a label
  twice) satisfies `Implements` vacuously, and the attribute does not yet reject it.
- **The emitted assembly comes from compiled evaluation of the printer.** The attribute evaluates
  Kraken's `toATT` on the program with compiled code, and links what it prints. Nothing yet checks,
  in the kernel or by decoding the object file, that the linked bytes are the proved program. (A
  standalone emitter and object checker exist, `AsmExternal.Emit` and `AsmExternal.ObjCheck`, but
  the build does not use them yet; that is PR 1e.)
- The facet reads the attribute's entries by casting them out of the `.olean`, and `include_asm`
  files are not tracked by Lake.

Only x86-64 Linux (ELF) is supported, with `UInt8`, `UInt16`, `UInt32`, `UInt64` and `Bool`
arguments (at most six) and results.

## Trusted base (milestone 0)

| Trusted | Why |
|---|---|
| Lean's kernel | checks every proof |
| Kraken's x86-64 semantics | the spec is stated in it |
| `Kraken.X64.toATT`, and the compiled code of Init, Std, Lean and Kraken that runs it | prints the assembly that is linked |
| GNU `as` and `ld` | assemble and link the printed source |
| The `@[asm_extern]` attribute and the `asm_extern.o` facet | each could wrongly accept |
| Lean's C ABI for `UInt8`–`UInt64` and `Bool` | maps arguments and results to registers |
| A real call meets Kraken's `SysV.Call`, including that the `d ≤ 128` bytes below `rsp` (the red zone) are usable by the callee | the call precondition assumes it |

## Using it from another package

```lean
require asm_external from git "https://github.com/kim-em/asm_external" @ "main"

module_data asm_extern.o : FilePath

lean_lib MyLib where
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]
```

The `asm_extern.o` module facet assembles the programs recorded by `@[asm_extern]` and links them
into every executable that imports the module. [`tests/downstream`](tests/downstream) is a complete
example package.

## Building

```
lake build          # the library and the tests
lake test           # run the linked assembly and check the results
cd tests/downstream && lake build && lake exe downstream
```

## Licence

Apache 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
