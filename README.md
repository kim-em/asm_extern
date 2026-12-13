# asm_external: verified assembly behind Lean's `@[extern]`

Lean's `@[extern "sym"]` replaces a definition's compiled code with a foreign symbol, and nothing
checks that the two agree. `asm_external` provides a checked replacement: write the function in
x86-64 assembly, prove with [Kraken](https://github.com/AeneasVerif/kraken) that the assembly
computes the Lean definition, and compiled code calls the assembly.

**What is checked today is a theorem in Kraken's model about a literal program, plus a logical
replay of its proof. Nothing yet checks the native code that is linked against that literal**, so
the guarantee does not yet extend to the compiled replacement (see [Status](#status)).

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

The guarantee above is weaker today than the one PLAN.md describes. What holds now is a theorem
in Kraken's model about a literal program, plus a logical replay of its proof. Nothing yet checks
the native code against that literal.

- **The statement is bounded and non-vacuous in the model.** The stack budget is part of
  `Implements` (`Implements (stack := d) prog entry f`, with `d ≤ 128`, the red zone), and
  `AsmExternal.Implements.exists_run` shows that, given a well-formed layout, a proof of
  `Implements` yields an actual run of the model from a state satisfying the call precondition to
  the postcondition.
- **The certificate is a kernel-checked theorem about the literal.** For `@[asm_extern foo_spec]
  def foo`, the attribute evaluates the program once, reifies the value as a canonical literal, and
  adds `foo._asm_frozen : prog = <literal> ∧ entry = "<entry>"`, which the kernel accepts only if
  `prog` unfolds to that literal (so `@[implemented_by]`, `opaque` and the like cannot change the
  program). It then adds `foo._asm_subset : IntProfile.admits <literal> "<entry>" = true` (the
  integer profile `int-v1`: register operands only, no `rsp` writes, no calls or indirect jumps,
  x86-64-v1, closed, unique labels that are plain assembler identifiers, ending in `ret`), a
  well-formed layout of the literal, and the certificate
  `foo._asm_verified : AsmExternal.Certified <literal> "<entry>" foo d`.
  `AsmExternal.Certified.exists_run` turns a certificate into a run of the model, and
  `AsmExternal.Certified.firstReturn` (the first-return theorem, `AsmExternal.Access`) shows that,
  for a return address outside the program's span, every execution runs to the routine's first
  `ret` without data requests other than reading the return slot, and that the state right after
  it satisfies the postcondition. All of these are
  added with kernel checking forced on and synchronous, the attribute refuses to run under
  `debug.skipKernelTC`, and a spec or certificate that depends on an axiom other than `propext`,
  `Classical.choice` and `Quot.sound` is an error.
- **Logical replay.** `lake run asm_extern_replay [MODULE…]` re-runs kernel checking on the
  dependency closure of every theorem named `…._asm_verified` in the given modules (by default,
  every built module of the root package, except those under `AsmExternal`), against a base
  environment of the pinned modules (`Init`, `Std`, `Lean`, `Kraken`, `AsmExternal`), one process
  per module, and audits the axioms again. The base is loaded from the toolchain and the build
  directories of the `Kraken` and `asm_external` packages, not through `LEAN_PATH`, and a module
  whose imports resolve to another copy of a pinned module is rejected. This catches a
  declaration that skipped kernel checking. It writes a replay record per module under
  `.lake/build/asm_extern/replay/`. It is theorem replay only: it selects theorems by their name
  and checks their kernel validity and axioms, not that the attribute produced them, that they
  have the attribute's canonical shape, or that they match what is linked (PRs 1e and 1f).

Known limitations, which the rest of milestone 1 closes:
- **No object-checked status.** The linked code is still produced by the milestone-0 pipeline: the
  attribute decodes the literal from the certificate's type, prints it with Kraken's `toATT`
  (compiled code), and the facet assembles the text with GNU `as`. Nothing yet decodes the object
  file and compares it with the literal. (A standalone emitter and object checker exist,
  `AsmExternal.Emit` and `AsmExternal.ObjCheck`, but the build does not use them yet; that is
  PR 1e.)
- **The access rule's per-row citations are unverified.** The first-return theorem is proved in
  Kraken's model, but the table that ties each admitted instruction row to the Intel SDM and AMD
  APM has not been checked against them (`docs/soundness.md` §15).
- **Replay is not tied to an image.** A replay record names the certificates and `.olean` files it
  checked, but nothing yet matches it to the objects linked into a particular executable. The
  toolchain's own `.olean` files (those under its `lib/lean`) are identified by the toolchain's
  version and commit, not hashed, which assumes the installation is not modified.
- The facet reads the attribute's entries by casting them out of the `.olean`; `include_asm` files
  are not tracked by Lake, and `include_asm` drops directives silently. The compiler's lowered
  signature, nullary functions and the build configuration (C backend, target, compiler flags) are
  not checked.

Only x86-64 Linux (ELF) is supported, with `UInt8`, `UInt16`, `UInt32`, `UInt64` and `Bool`
arguments (at most six) and results.

## Trusted base (milestone 1, after PR 1b)

| Trusted | Why |
|---|---|
| Lean's kernel | checks every proof and every declaration the attribute generates; for replayed modules, re-checks each certificate's closure against the pinned modules |
| Kraken's x86-64 semantics | the spec is stated in it |
| Provenance of `.olean` files | every contributing `.olean` was produced with kernel checking on. For modules checked by `lake run asm_extern_replay`, this is reduced to the pinned modules (`Init`, `Std`, `Lean`, `Kraken`, `AsmExternal`) |
| The elaborating process while the program is evaluated | the freeze runs the program's compiled code once; a wrong value is rejected by the kernel, but a corrupted process could store an unchecked declaration (which replay re-checks) |
| `Kraken.X64.toATT`, the compiled code of Init, Std, Lean and Kraken that runs it, and `AsmExternal.unreifyProgram` | decode the certified literal and print the assembly that is linked |
| GNU `as` and `ld` | assemble and link the printed source |
| The `@[asm_extern]` attribute, the `asm_extern.o` facet and `asm_extern_replay` | each could wrongly accept. (The subset check is not in this row: the kernel evaluates it on the literal) |
| Lean's compiler, including its call-site substitutions | which Lean calls of `foo` compile to a call of the assembly |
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
example package. `lake run asm_extern_replay` in the downstream package replays the certificates
of every module of its libraries against the pinned modules.

## Building

```
lake build                  # the library and the tests
lake test                   # run the linked assembly and check the results
lake run asm_extern_replay  # replay every test module's certificates against the pinned modules
cd tests/downstream && lake build && lake exe downstream && lake run asm_extern_replay
```

## Licence

Apache 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
