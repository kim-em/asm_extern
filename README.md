# asm_external: verified assembly behind Lean's `@[extern]`

Lean's `@[extern "sym"]` replaces a definition's compiled code with a foreign symbol, and nothing
checks that the two agree. `asm_external` provides a checked replacement: write the function in
x86-64 assembly, prove with [Kraken](https://github.com/AeneasVerif/kraken) that the assembly
computes the Lean definition, and compiled code calls the assembly.

**What `lake build` checks today is a theorem in Kraken's model about a literal program, and that
the object file built for each routine encodes exactly that literal (object-checked), against the
threat model of [`docs/soundness.md`](docs/soundness.md) §1.1: arbitrary Lean source, mistaken
lakefile settings and stale build state, but not hand-written files in `.lake` or lakefile code
written to subvert the checks. A separate command, `lake run asm_extern_replay`, replays the
proofs. Nothing yet checks the linked executable**, so
the guarantee does not yet extend to what a call in the final image runs (see [Status](#status)).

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
in Kraken's model about a literal program; an object check, on every build, of each routine's
object file against the literal of a certificate that the reader audited, built in the supported
configuration; and, when you run it, a logical replay of the proofs. Nothing yet checks the linked
image. The object check assumes, as the whole design does, the threat model of
`docs/soundness.md` §1.1. In scope: arbitrary Lean source in the root and downstream packages
(lakefiles excluded); lakefile settings made by mistake that leave the supported configuration
(the configuration checks catch unsupported configurations, not malicious ones); and stale or
partial state left by genuine earlier builds, including Lake's artifact-cache restores of them.
Out of scope: files in `.lake` written by anything other than Lake and the facets (a substituted
checker executable, a hand-written C file or `.olean` with a matching Lake hash); lakefile code
written to subvert the checks (a package alias that rebinds `asm_external`, a replaced facet); and
files modified while a build runs. The defence against tampered build state is a clean build from
source in a fresh checkout followed by `lake run asm_extern_replay`, which also re-type-checks
each certificate's closure against the modules it pins. The `.olean` files Lake reports are taken
to be the output of kernel-checked elaboration (the provenance row of the trusted base, which
replay reduces).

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
  and checks their kernel validity and axioms, not that the attribute produced them or that
  they have the attribute's canonical shape (the reader's checks, below), nor that they match
  what is linked (PR 1f).
- **Object-checked.** `@[asm_extern]` stores a manifest `foo._asm_manifest` (JSON: symbol,
  literal, signature, C prototype, prototype, emitted source, `include_asm` inputs) next to the
  certificate. Both facets below run on every build and cache no check result, so no record an
  earlier build left in `.lake` is reused as evidence. For each library, the `asm_extern.read`
  facet first checks the supported configuration (below), then runs `asm_extern_read` (this
  package's, identified by its directory, not a same-named target or package elsewhere) on the exact `.olean` parts of every module of the library and of
  every module they import outside the toolchain, each checked against Lake's hash for that build,
  with no `LEAN_PATH` lookup. In every one of those modules, the reader requires the extern
  registrations under the reserved prefix `asm_extern_` (every extern symbol a canonical C
  identifier, no exported name under the prefix, and no inline pattern that could reach the
  preprocessor, inline assembly or the prefix: see `docs/soundness.md` §8.3 for the list), the
  certificates and the manifests to correspond one to one; requires each
  certificate's type to be exactly the one rebuilt from its manifest, and its closure to use no
  axiom but `propext`, `Classical.choice` and `Quot.sound`; checks the prototype, the extern
  entry, the declared borrow bits, the compiler's final signature, the C prototype it derives from
  that signature, and the `include_asm` inputs it recomputes from the spec; and writes, per
  routine, the certified literal, with the digest of each module's records in the inventory. The
  `asm_extern.o` facet then reads those records once, requires their digest and fields to match
  the inventory, assembles the recorded source with GNU `as`, runs the object checker
  `asm_extern_objcheck` (LLVM's disassembler) against the certified literal, which writes the
  evidence (with the digest of the bytes it checked) only after the comparison succeeds, checks
  the derived C prototype in the module's C file, links the routine objects with `ld -r` once each
  still has its evidence's digest, and checks that the aggregate holds exactly the checked
  sections and symbols before recording its digest and which member carries each routine. The
  attribute itself checks, in advance, that the compiler will lower the declaration with the
  expected signature (`compiler.ignoreBorrowAnnotation` is caught), and rejects nullary functions.

Known limitations, which the rest of milestone 1 closes:
- **No image-checked status.** The objects are checked, but not the executable they are linked
  into: nothing yet checks the link (its inputs and flags, the caller objects), where each
  routine ends up in the image, which definition of each symbol a call binds to, or CET
  (PR 1f).
- **The access rule's per-row citations are unverified.** The first-return theorem is proved in
  Kraken's model, but the table that ties each admitted instruction row to the Intel SDM and AMD
  APM has not been checked against them (`docs/soundness.md` §15).
- **Replay is not tied to an image.** A replay record names the certificates and `.olean` files it
  checked, but nothing yet matches it to the objects linked into a particular executable. The
  toolchain's own `.olean` files (those under its `lib/lean`) are identified by the toolchain's
  version and commit, not hashed, which assumes the installation is not modified.
- `include_asm` files are tracked per library, not per module (see the manual below).
- **The override hygiene check is pending.** The design note's check on `@[implemented_by]`,
  `@[extern]`, `@[export]` and `@[csimp]` overrides of `foo` and its prototype (§12, check 6, and
  fixtures 4d–4e) is not implemented. It is hygiene, not part of the guarantee, but it is still
  owed.

Only x86-64 Linux (ELF) is supported, with `UInt8`, `UInt16`, `UInt32`, `UInt64` and `Bool`
arguments (at most six) and results.

## Trusted base (milestone 1, after PR 1e)

| Trusted | Why |
|---|---|
| Lean's kernel | checks every proof and every declaration the attribute generates; for replayed modules, re-checks each certificate's closure against the pinned modules |
| Kraken's x86-64 semantics | the spec is stated in it |
| Provenance of `.olean` files | every contributing `.olean` was produced with kernel checking on. For modules checked by `lake run asm_extern_replay`, this is reduced to the pinned modules (`Init`, `Std`, `Lean`, `Kraken`, `AsmExternal`) |
| The elaborating process while the program is evaluated | the freeze runs the program's compiled code once; a wrong value is rejected by the kernel, but a corrupted process could store an unchecked declaration (which replay re-checks) |
| `AsmExternal.unreifyProgram`, and the compiled code of Init, Std, Lean and Kraken that runs the reader and the object checker | decode the certified literal that the object is compared with. (The emitter `AsmExternal.Emit.emit` is no longer in this row: an object it misprints fails the object check) |
| GNU `as` and `ld` | `as` assembles the printed source, but the object check compares its output with the literal; `ld` links the image, which is not checked yet |
| LLVM's disassembler (`llvm-objdump`, `llvm-readobj` 15) | decodes each routine's object for the object check |
| The `@[asm_extern]` attribute, the `asm_extern.read` and `asm_extern.o` facets, `asm_extern_read`, `asm_extern_objcheck` and `asm_extern_replay` | each could wrongly accept. (The subset check is not in this row: the kernel evaluates it on the literal) |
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

The `asm_extern.o` module facet assembles the programs recorded by `@[asm_extern]`, checks the
objects, and links them into every executable that imports the module. It runs the reader once
per library, on every module of the library, so every module of a library with this facet must
build. [`tests/downstream`](tests/downstream) is a complete example package. `lake run
asm_extern_replay` in the downstream package replays the certificates of every module of its
libraries against the pinned modules.

## Manual

**Declaring a routine.** `@[asm_extern foo_spec] def foo := P` requires `foo` to be defined as its
executable prototype: a constant `P` (or its eta-expansion), of a type with 1 to 6 arguments of
type `UInt8`, `UInt16`, `UInt32`, `UInt64` or `Bool` (optionally borrowed, `@&`), and a result of
one of these types. The certificate is about `foo`, and so about `P`.

**`include_asm`.** `include_asm "f.s"` reads a file relative to the Lean file. It accepts what C
compilers print around a single routine: before the entry label (the first label), `.text`,
`.file`, `.ident`, alignment directives, `.globl`/`.type` for the entry alone and the
`.note.GNU-stack` section; `.cfi_*` inside the routine; after `.size` for the entry, only
`.cfi_endproc`, `.ident` and the stack note. Any other directive, a `;` statement separator, or
a directive on a label's line is an error, naming the line. The file's path and SHA-256 are kept
in the term itself, so they are found wherever the program goes (a definition, the spec's
statement, an entry computed from it), and the manifest lists them.

Lean does not tell Lake which files a module read, so the supported setup makes every module of
the library depend on the directory of assembly files:

```lean
input_dir asm_sources where
  path := "MyLib"
  filter := .extension (.mem #["s", "S"])

lean_lib MyLib where
  needs := #[asm_sources]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]
```

Editing a `.s` file then re-elaborates the library's modules, and the edited routine's proof is
checked again. This is coarser than necessary (every module of the library is rebuilt), and
rc2 offers no per-module mechanism (`docs/soundness.md`, Q8). Without `needs`, an edit is not
seen by Lake; the facet then fails with "asm_extern: `f.s` changed since `M` was elaborated
(sha256 … recorded, now …). Add the directory to the library's `needs` (see the manual)." rather
than link the stale routine.

**Supported configuration.** Checked by the facet on every build, before the reader runs: the C
backend (not `backend := .llvm`); the toolchain's C compiler targeting `x86_64-*-linux-gnu`, with a
probe compiled under the library's flags confirming LP64 x86-64 Linux; none of `LEAN_CC`,
`CCC_OVERRIDE_OPTIONS`, `CPATH`, `C_INCLUDE_PATH`, `CPLUS_INCLUDE_PATH`, `OBJC_INCLUDE_PATH`,
`OBJCPLUS_INCLUDE_PATH`, `COMPILER_PATH`, `GCC_EXEC_PREFIX`, `LIBRARY_PATH` or `LEAN_AR` set;
the package not `bootstrap := true` (which makes Lake compile its C against other headers);
`moreLeancArgs` drawn only from `-O0 -O1 -O2 -O3 -Os -g -g0 -fomit-frame-pointer
-fno-omit-frame-pointer`; and `weakLeancArgs`, `moreLinkArgs` and `weakLinkArgs` empty, on the
library, and on every package, library and executable of its own package and of the root package
(other packages are the image check's). The tools on `PATH` must be GNU `as`
and `ld`, and `llvm-objdump` and `llvm-readobj` from LLVM 15.

**Cost** (`docs/soundness.md`, Q19). The reader is one process per library, on every build, and
imports every module of it. Measured on a development machine (`asm_extern_read` writes its own
timing to `.lake/build/asm_extern/lib/<lib>/timing.json`): for this repository's test library (16
modules, 12 routines), about 0.5 s to import and 0.3 s for the checks, 1.0 s per process in
total, with 1.1 GB peak resident memory, mostly the memory-mapped `.olean` files of Lean and
Kraken; for `tests/downstream` (1 module, 2 routines), 0.5 s to import, 0.26 s for the checks,
1.1 s in total. The import cost is dominated by Lean and Kraken, so it barely grows with the
library. Because nothing is cached, a no-op `lake build` also re-runs the configuration check, the
reader, and the assembly and object checks of every routine: about 5.5 s for this repository and
2.2 s for `tests/downstream`.

## Building

```
lake build                  # the library and the tests
lake test                   # run the linked assembly and check the results
lake run asm_extern_replay  # replay every test module's certificates against the pinned modules
cd tests/downstream && lake build && lake exe downstream && lake run asm_extern_replay
cd tests/reader-fixture && ./run.sh   # the reader, facet and configuration fixtures
```

## Licence

Apache 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
