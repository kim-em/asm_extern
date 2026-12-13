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

Pre-release. This is a port of a working prototype; the soundness hardening, proof automation and
documentation described in [PLAN.md](PLAN.md) are still to come. Progress is tracked in
[STATUS.md](STATUS.md), and branch dependencies in [DEPENDENCIES.md](DEPENDENCIES.md).

Only x86-64 Linux (ELF) is supported, with `UInt8`, `UInt16`, `UInt32`, `UInt64` and `Bool`
arguments (at most six) and results.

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
