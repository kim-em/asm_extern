# asm_extern: verified assembly behind Lean's `@[extern]`

Formerly `asm_external` (renamed on 2026-12-14, so that the names agree with the attribute
`@[asm_extern]`).

Lean's `@[extern "sym"]` replaces a definition's compiled code with a call to a foreign symbol,
and Lean does not check that the two agree. With `asm_extern`, you write the function in x86-64
assembly and prove with [Kraken](https://github.com/AeneasVerif/kraken) that the assembly computes
the Lean definition; compiled code then calls the assembly.

**For an executable or shared library that passes `lake run asm_extern_imagecheck`, a native
call to a routine runs bytes that a kernel-checked theorem, in Kraken's model, proves compute the
Lean definition** (image-checked; [`docs/soundness.md`](docs/soundness.md) §1 states the guarantee
exactly). The call must come from the same ELF component and meet the call profile B1–B13 of
`docs/soundness.md` §3.3 (among them: an aligned stack, a usable red zone, a clear direction flag,
no unwinding, a caller compiled by Lean's C backend in the supported configuration, and a shadow
stack, if active, that agrees with the return slot), with a return address outside the routine's
own section, and while no other code in the process writes the routine's bytes or what reaches
it (the image's own code is trusted not to patch it at run time; see the trusted base). `lake
build` alone checks the theorem and that the object file built for each routine
encodes exactly its literal (object-checked). `lake run asm_extern_replay --image` additionally
re-checks the image's certificates in the kernel against the pinned modules (replay-checked). All
of this is against the threat model of §1.1: arbitrary Lean source, mistaken lakefile settings and
stale build state, but not hand-written files in `.lake` or lakefile code written to subvert the
checks (see [Status](#status) and [the three build levels](#the-three-build-levels)).

## Demo

The smallest example, from [`tests/AsmExternTests/Double.lean`](tests/AsmExternTests/Double.lean):

```lean
asm_extern def double (x : UInt64) : UInt64 := x + x
  implemented_by ⸨prog|
double:
  leaq (%rdi,%rdi), %rax
  ret⸩ at "double"
  proof by asm_vcgen
```

The command writes four declarations: the prototype `double.prototype` (the body, `x + x`), the
program `double.prog`, the theorem `double.spec : Implements double.prog "double"
double.prototype`, and `double := double.prototype` with the attribute
`@[asm_extern double.spec]`. They can also be written out by hand, as SipHash below is.

The kernel and every proof see `double = double.prototype`. The compiled program calls the two
instructions above. `@[asm_extern]` refuses to do this unless `double.spec` proves, against Kraken's
x86-64 semantics, that those instructions compute `double.prototype` under the System V calling
convention. The tactic `asm_vcgen` runs the program symbolically with Kraken's `kstep`, proves
the calling convention (return address, stack, direction flag, callee-saved registers, the
caller's memory), and reduces the rest to an equation in `BitVec` about the arguments, here
`x.toBitVec + x.toBitVec = (double.prototype x).toBitVec`. It closes that equation with `simp`;
when `simp` cannot, the equation is left for a closing tactic such as `grind`. The same proof
written out step by step is in [the manual](https://kim-em.github.io/asm_extern/specs/) and in
`double_spec'` in the test file.

**A larger example: [SipHash-1-3](examples/SipHash/README.md)** (walked through in
[the manual](https://kim-em.github.io/asm_extern/examples/#siphash)). It applies the same method
to the 86 instructions clang writes for the keyed hash that Rust's hash maps use, read unedited
from clang's `.s` file. The prototype is the algorithm from the paper; the proof is `asm_vcgen`, one
`simp` and `grind`, and checks in about 6 seconds. Clang reorders operations, fuses
a rotate and an xor into `shrd`, and drops an update that cancels; the proof does not depend on
these details. The demo then runs the verified
assembly next to Lean's own compiled code:

```
ok   assembly and Lean agree on 1000000 random inputs (0 mismatches)
time per call (10000000 calls): assembly 11.5 ns, Lean 32.6 ns
```

**A loop over a Lean object: [FNV-1a](examples/FNV1a/README.md).** `ByteArray.fnv1a` takes a
borrowed `@& ByteArray`, which the routine receives as a `lean_object*` and reads directly: the
size field, then the bytes, one per iteration of a nine-instruction loop. The proof is a loop
invariant (`tailrec_loop`), and each byte load's bounds goal comes from the loop condition. The
object is a read-only fact about memory, which only names the size field and the data
(`docs/objects.md`), and a locality theorem shows that a real run, in the whole process's memory,
reads nothing else, not even the reference count in the object's header.

### How to run

On x86-64 Linux, with [elan](https://github.com/leanprover/elan), GNU binutils, and LLVM 15's
`llvm-objdump` and `llvm-readobj` first on `PATH` (Ubuntu 24.04: `sudo apt install llvm-15` and
`export PATH=/usr/lib/llvm-15/bin:$PATH`):

```
git clone https://github.com/kim-em/asm_extern && cd asm_extern
lake build                                       # every proof, subset check and object check
lake exe siphash_demo                            # SipHash: test vectors, comparison, timing
lake exe fnv1a_demo                              # FNV-1a over ByteArrays: vectors, allocators, timing
lake run asm_extern_imagecheck siphash_demo      # check the linked executable's bytes
lake run asm_extern_replay --image siphash_demo  # re-check the certificate in the kernel
lake test                                        # the test suite, `double` included
```

**The manual**, a guide from a first routine to what is checked and trusted, is at
<https://kim-em.github.io/asm_extern/>. Its source is the Verso document in [`manual/`](manual);
build it with `cd manual && lake build && lake exe manual`, which writes the HTML to
`manual/_out/html-multi`.

## Status

`asm_extern` is pre-release. It is a port of a working prototype to Lean `v4.37.0-rc2`. The soundness hardening
of milestone 1 is done; the adversarial ABI tests, proof automation and documentation described in
[PLAN.md](PLAN.md) are still to come. Progress is
tracked in [STATUS.md](STATUS.md), and branch dependencies in [DEPENDENCIES.md](DEPENDENCIES.md).

Milestone 1 (soundness closure) is complete, `USize` signatures included (PR 1g). What holds is
a theorem in Kraken's model about a
literal program; an object check, on every build, of each routine's object file against the
literal of a certificate that the reader audited, built in the supported configuration; an image
check of the linked executable or shared library, when you run it; and a logical replay of the
proofs, bound to that image. All of it assumes, as the whole design does, the threat model of
`docs/soundness.md` §1.1. In scope: arbitrary Lean source in the root and downstream packages
(lakefiles excluded); lakefile settings made by mistake that leave the supported configuration
(the configuration checks catch unsupported configurations, not malicious ones); and stale or
partial state left by genuine earlier builds, including Lake's artifact-cache restores of them.
Out of scope: files in `.lake` written by anything other than Lake and the facets (a substituted
checker executable, a hand-written C file or `.olean` with a matching Lake hash); lakefile code
written to subvert the checks (a package alias that rebinds `asm_extern`, a replaced facet); and
files modified while a build runs. The defence against tampered build state is a clean build from
source in a fresh checkout followed by `lake run asm_extern_replay`, which also re-type-checks
each certificate's closure against the modules it pins. The `.olean` files Lake reports are taken
to be the output of kernel-checked elaboration (the provenance row of the trusted base, which
replay reduces).

- **The statement is bounded and non-vacuous in the model.** The stack budget is part of
  `Implements` (`Implements (stack := d) prog entry f`, with `d ≤ 128`, the red zone), and
  `AsmExtern.Implements.exists_run` shows that, given a well-formed layout, a proof of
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
  `foo._asm_verified : AsmExtern.Certified <literal> "<entry>" foo d`.
  `AsmExtern.Certified.exists_run` turns a certificate into a run of the model, and
  `AsmExtern.Certified.firstReturn` (the first-return theorem, `AsmExtern.Access`) shows that,
  for a return address outside the program's span, every execution runs to the routine's first
  `ret` without data requests other than reading the return slot, and that the state right after
  it satisfies the postcondition. All of these are
  added with kernel checking forced on and synchronous, the attribute refuses to run under
  `debug.skipKernelTC`, and a spec or certificate that depends on an axiom other than `propext`,
  `Classical.choice` and `Quot.sound` is an error.
- **Logical replay.** `lake run asm_extern_replay [MODULE…]` re-runs kernel checking on the
  dependency closure of the certificates of the given modules (by default, every built module of
  the root package, except those under `AsmExtern`), against a base environment of the pinned
  modules (`Init`, `Std`, `Lean`, `Kraken`, `AsmExtern`), one process per module, and audits the
  axioms again. The certificates are the ones the reader's inventory lists (each with the hash of
  its type), not theorems selected by name, and every `.olean` file replayed outside the toolchain
  must be one the reader read, with the same SHA-256. The base is loaded from the toolchain and
  the build directories of the `Kraken` and `asm_extern` packages, not through `LEAN_PATH`, and
  a module whose imports resolve to another copy of a pinned module is rejected. This catches a
  declaration that skipped kernel checking. It writes a replay record per module, with the
  SHA-256 of every `.olean` part it loaded (the toolchain's included), under
  `.lake/build/asm_extern/replay/`. `--image` binds it to an image-checked image (below).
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
  expected signature (`compiler.ignoreBorrowAnnotation` is caught), and rejects nullary functions,
  and, as hygiene, a compiler override (`@[implemented_by]`, `@[extern]`, `@[export]`, or a
  `@[csimp]` lemma) on `foo` or its prototype.
- **Image-checked.** `lake run asm_extern_imagecheck TARGET…` (an executable, or `LIB:shared`)
  performs the link itself, with Lake's link command, and checks the result
  (`docs/soundness.md` §3.4, §9.3–9.5). It checks the configuration of every library that
  contributes a module; compiles every linked module's C file again with the checked arguments and
  requires the result to be byte-identical to the object linked (so an object built under other,
  untraced options, or restored from elsewhere, is caught); runs the reader on every linked
  module; links with a link map, the linker's input trace, its garbage-collection report and a
  symbol trace of every routine; and records the SHA-256 of every input. The checker
  `asm_extern_imagecheck` then derives the routines from the link map (not the symbol table) and,
  for each, requires the section to come from its facet aggregate's recorded member, a single
  local `STT_FUNC` definition at the mapped address with the checked size and no `.dynsym` entry,
  the bytes at that address in exactly one executable, non-writable segment to be the checked
  bytes, no dynamic relocation to write into them (unsupported relocation types, `DT_REL`,
  `DT_RELR` and `DT_TEXTREL` are rejected), the symbol trace to show the definition coming only
  from the checked aggregate and references only from checked caller objects, and each caller's C
  prototype to be the reader's. It also reads the symbol tables of every link input (archive
  members included): outside the checked aggregates and caller objects, no symbol may have the
  reserved prefix, and a caller may only reference routines its C file names, by global
  undefined symbols (not weak). Any reserved symbol that is not a checked routine, any
  reference to one from another component, and an IBT-marked image are rejected. The checked image
  is written, with its record `image.json` (its SHA-256, kind, SHSTK marking and every routine,
  retained or discarded, the target's kind, package and name, and the toolchain's commit and
  sysroot), to `.lake/build/asm_extern/image/<kind>/<package>/<name>/` (`<kind>` is `exe` or
  `shared`), the image itself in its `elf/` subdirectory (so no file name collides with a
  record); Lake's
  own build of the target is not changed. Every routine of every linked module must be in the
  record, retained or removed by the linker; each linked aggregate must be the result of the
  current build's `asm_extern.o` facet job, whose binding records the reader record, library
  inventory, member record and evidence it was checked against; and the link may take objects
  only from the native facets of its modules (no `moreLinkObjs`, extern libraries or
  `moreLinkLibs`).

Known limitations:
- **Only checked images carry the guarantee.** `lake build` and `lake exe` produce Lake's own
  link of the target, which is object-checked only; the image-checked one is the copy that `lake
  run asm_extern_imagecheck` writes under `.lake/build/asm_extern/image/`. Calls across shared
  libraries (including the dynlibs of `precompileModules`), indirect entry under IBT, the
  interpreter and the LLVM backend are outside the guarantee; the first two are rejected by the
  image check.
- **`#eval` runs the prototype.** `#eval` and `#eval!` of a term that names an
  `@[asm_extern]` declaration warn that the verified assembly is not run, and use the Lean
  prototype in its place (`AsmExtern/Eval.lean`; in a `module`, the prototype's module needs a
  `meta import`); `#reduce` warns likewise. Only compiled executables run the assembly. A call
  through another definition is refused when that definition is in the same module, and otherwise
  fails with Lean's "could not find native implementation" error.
- **The ISA documentation is trusted.** The table that ties each admitted instruction row to the
  Intel SDM and AMD APM was checked against named editions (`AsmExtern/Access/Rows.lean`,
  `docs/soundness.md` §6.2); that the manuals describe the hardware, and that Kraken matches them
  on the admitted rows, stays in the trusted base. `btc` is outside the profile: the APM leaves ZF
  undefined after it, but Kraken keeps ZF.
- **The compiler decides which Lean calls reach the routine.** The guarantee is about
  transfers to the routine's symbol. A `@[csimp]` lemma or `@[implemented_by]` added in a later
  module can redirect source-level calls; the attribute's override check is hygiene only.
- `include_asm` files are tracked per library, not per module (see the manual below).
- **`USize` specs may assume a 64-bit platform, and only that.** `USize` is encoded as its zero
  extension to 64 bits. A spec may be stated as `System.Platform.numBits = 64 → Implements …`, and
  then wrapping arithmetic such as `x + y` can be proved (`usize_toUInt64_add`); a spec without
  the premise must be true at 32 bits too. The certificate of a `USize` or `ISize` signature is
  always under the premise, which the configuration check discharges for the image
  (`docs/soundness.md` §2.4). A `USize` signature is accepted only where
  `System.Platform.numBits = 64`, and the configuration check requires a 64-bit `size_t`.
- **A checked `LIB:shared` links only its own modules.** Lake's own link of a shared library also
  links the shared libraries of the libraries it imports. The checked link does not, so calls
  into those libraries are calls into another component. A reference to a routine of an
  imported module is rejected (`docs/soundness.md` §9.3).

Only x86-64 Linux (ELF) is supported. Arguments (at most six integer and eight floating-point
ones in the integer profile; in the float profile, up to 16 more on the stack, stated as
`ImplementsFloat … (stackArgs := k)`, `docs/stack.md`) and results are scalars: `UInt8`–`UInt64`, `Bool`, `USize`, `Int8`–`Int64`, `ISize`, `Char`,
enumerations, structures with one relevant field (such as `Subtype`), and `Float32` and `Float`;
`Prop` arguments and type arguments `(α : Type)` are erased (`docs/soundness.md` §10.1, §10.3). In the float profile, an argument may
also be a borrowed `@& ByteArray`, `@& FloatArray`, `@& String`, `@& Array UInt8`,
`@& Array UInt32`, `@& Array UInt64` or `@& Array Float`, which the routine may read but not write
(`docs/objects.md`);
owned objects and object results are not supported.

## Trusted base (milestone 1)

| Trusted | Why |
|---|---|
| Lean's kernel | checks every proof and every declaration the attribute generates; for replayed modules, re-checks each certificate's closure against the pinned modules |
| Kraken's x86-64 semantics, and hardwarefloat's binary32/binary64 specification that its SSE rows call | the spec is stated in it |
| Provenance of `.olean` files | every contributing `.olean` was produced with kernel checking on. For modules checked by `lake run asm_extern_replay`, this is reduced to the pinned modules (`Init`, `Std`, `Lean`, `Kraken` with hardwarefloat's `X86Float`, `AsmExtern`) |
| The elaborating process while the program is evaluated | the freeze runs the program's compiled code once; a wrong value is rejected by the kernel, but a corrupted process could store an unchecked declaration (which replay re-checks) |
| `AsmExtern.unreifyProgram`, and the compiled code of Init, Std, Lean and Kraken that runs the reader and the object checker | decode the certified literal that the object is compared with. (The emitter `AsmExtern.Emit.emit` is no longer in this row: an object it misprints fails the object check) |
| GNU `as` and `ld` | `as` assembles the printed source, but the object check compares its output with the literal; `ld -r` builds each module's aggregate, which the aggregate check compares with the checked objects |
| The toolchain's linker (LLD) and the dynamic loader | LLD links the image (Lake's link command); the image check reads its link map, input trace and symbol trace, and checks the image's bytes, symbols, segments and dynamic relocations, but trusts that the loader maps the file as its program headers say |
| The toolchain's C compiler | compiles callers; the image check requires each caller object to be its deterministic recompilation with the checked arguments, but trusts that the code passes the right registers |
| LLVM's disassembler (`llvm-objdump`, `llvm-readobj` 15) | decodes each routine's object for the object check |
| The `@[asm_extern]` attribute, the `asm_extern.read` and `asm_extern.o` facets, `asm_extern_read`, `asm_extern_objcheck`, `lake run asm_extern_imagecheck` and `asm_extern_imagecheck`, `lake run asm_extern_replay` and `asm_extern_replay` | each could wrongly accept. (The subset check is not in this row: the kernel evaluates it on the literal) |
| Lean's compiler, including its call-site substitutions | which Lean calls of `foo` compile to a call of the assembly |
| Lean's C ABI for `UInt8`–`UInt64`, `Bool`, `USize` (as `size_t`), `Float32` (as `float`), `Float` (as `double`) and borrowed `ByteArray`, `FloatArray`, `String` and arrays of scalars (as `lean_object*`) | maps arguments and results to registers (`Float32` and `Float` in the low 32 or 64 bits of `xmm0`–`xmm7`, counted independently of the integer registers, the result in `xmm0`; `docs/floats.md` §4; an object pointer as an integer argument, `docs/objects.md` §1). For `USize` and `ISize`, that the runtime's `System.Platform.numBits` is 64 (the attribute and the configuration check test it, and the probe tests that `size_t` is 64 bits) |
| Lean's representation of the types of `docs/soundness.md` §10.1 | a structure with one relevant field (`Int8`–`Int64`, `ISize`, `Char`, `Subtype`, user structures) is passed as that field, an enumeration as its constructor index, and a `Prop` argument not at all. The reader checks the C type against the compiler's final signature for every routine; the value is what the fixtures test |
| No other code in the image writes the routine's bytes, or what reaches it, at run time | the image check shows what the file maps, not what the process does later: any FFI or C linked into the image could patch the routine (with `mprotect`, say), and so could a function that an inline extern pattern calls. The reader's inline guard is a token and parenthesis filter, not a C parser: it rejects braces, `;`, string and character literals, `#` other than `#N`, preprocessor and attribute keywords, `asm`, `typeof` and unbalanced parentheses, so a pattern cannot add file-scope C or name a routine in pieces; an expression it allows can still call functions with side effects (`docs/soundness.md` §8.3) |
| A real call meets Kraken's `SysV.Call`, including that the `d ≤ 128` bytes below `rsp` (the red zone) are usable by the callee | the call precondition assumes it. A `float-v1` routine may store there and reload what it stored, so this includes that no signal handler or other code of the thread writes there during the call (the psABI's red zone; `docs/stack.md` §5) |
| For `float-v1` routines with stack arguments: the arguments beyond the registers of their class are in the eightbytes `rsp + 8 + 8i`, in argument order, as the psABI places them (`docs/stack.md` §5, B16) | the precondition describes them there (`StackArgs`). The attribute and the reader check their number against the signature; the placement is what the C and Lean fixtures test |
| For `float-v1` routines with borrowed objects: the layout of `lean.h`'s objects (for `ByteArray` and `FloatArray`, `m_size` at offset 8 and the elements from offset 24; a `FloatArray`'s elements as binary64 encodings, any NaN pattern for a NaN; for `String`, `m_size` (bytes and the NUL) at offset 8, `m_length` (characters) at offset 24 and the UTF-8 bytes from offset 32, and that the bytes are well-formed UTF-8 with `m_length` their number of characters; for `Array`, `m_size` at offset 8 and the element words from offset 24, each `lean_box(x)` for a `UInt8` or `UInt32` and a pointer to a box with the value at offset 8 for a `UInt64` or `Float`), and that each object is live, 8-byte aligned and unchanged in its footprint (`m_size` and the data) during the call (`docs/objects.md` §2, §9) | the precondition describes the footprint as part of the caller's memory. The offsets are asserted against the toolchain's `lean.h`, and the runtime's objects (each allocation path, the compacted form) are compared with the model by the fixtures. The header, whose reference count other threads may change, is outside the footprint, and `CertifiedFloat.firstReturn_frame` proves that a run in any larger memory reads only what the run in the footprint reads |
| For `float-v1` routines: at every call, MXCSR's control bits are the default (round to nearest, exceptions masked, no FTZ or DAZ), and alignment checking is off (`docs/floats.md` §4, B14 and B15) | Kraken's SSE semantics is hardwarefloat's default environment, and has no MXCSR; no `float-v1` instruction writes MXCSR's control bits or touches x87/MMX state (arithmetic rows set its status flags, which are caller-saved and not part of the guarantee) |

## Using it from another package

```lean
require asm_extern from git "https://github.com/kim-em/asm_extern" @ "main"

module_data asm_extern.o : FilePath

lean_lib MyLib where
  globs := #[.submodules `MyLib]
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]
```

The `asm_extern.o` module facet assembles the programs recorded by `@[asm_extern]`, checks the
objects, and links them into every executable that imports the module. It runs the reader once
per library, on every module of the library, so every module of a library with this facet must
build; `globs` makes those modules the files under `MyLib/` (without it the library's one module
is `MyLib`, which must then exist). The `module_data` line and the `nativeFacets` override are
both needed: Lake links into an executable the native facets of each library its modules belong
to, a dependency cannot add a facet to another package's library, and a lakefile cannot import a
dependency's code, so the facet's type must be declared where it is used.
[`tests/downstream`](tests/downstream) is a complete example package. In it,
```
lake run asm_extern_imagecheck downstream        # image-checked: .lake/build/asm_extern/image/exe/asm_extern_downstream/downstream/
lake run asm_extern_replay --image downstream    # replay-checked: .../downstream/replay.json
.lake/build/asm_extern/image/exe/asm_extern_downstream/downstream/elf/downstream
```
check the executable, replay its certificates, and run the checked copy.

## Manual

### The three build levels

- **Object-checked**: what `lake build` gives. The facets ran: for every routine, the object
  assembled from the printed source matches the literal of a certificate that passed the reader's
  audit, built in the supported configuration. Nothing is said about the linked image.
- **Image-checked**: `lake run asm_extern_imagecheck TARGET` passed for the image. This is the level
  at which the guarantee of `docs/soundness.md` §1 holds: a native transfer to a routine's symbol
  in that image, from the same ELF component, meeting the call profile B1–B13 of
  `docs/soundness.md` §3.3 and with a return address outside the routine's section, runs the
  checked bytes, which the certificate proves compute the Lean definition. The checked image and
  its record `image.json` are in `.lake/build/asm_extern/image/<kind>/<package>/<name>/` (`exe`
  or `shared`; `LIB:shared` is `shared/<package>/LIB`), the image in `elf/`; ship that file. The SHSTK marking of the
  image is reported: the routine objects carry the SHSTK property, but Lean's C objects do not,
  so a supported link is unmarked. (The supported Lake invocation does not allow the link flag
  `-z shstk`; that the checker accepts and marks such a link is shown by a standalone checker
  fixture, `tests/image-fixture`, not by a supported build.)
- **Replay-checked**: in addition, `lake run asm_extern_replay --image TARGET` passed. It requires
  `image.json` to be the record of that target (kind, package and name), the checked image and
  the inventory of the image check's reader run to still have the digests in `image.json`, and
  the image's routines, retained or discarded, to be exactly the inventory's. It takes the pinned
  `Kraken` through `asm_extern`'s own dependency on it, which must not be the root package and
  must be a clean git checkout at the revision `asm_extern`'s manifest pins, and the toolchain
  to be the one recorded in `image.json` (commit and sysroot). It replays every module with a
  routine, with exactly the certificates of that inventory, importing exactly the `.olean` files
  Lake's build results named for the reader (the parts outside the toolchain with the SHA-256 the
  reader recorded; the toolchain's bound by its identity), against the pinned modules. Its
  records are published together only when every module passes. Its record, `replay.json`
  beside `image.json`, holds the image's ELF digest, the toolchain and the digests of the image
  record, the inventory and every per-module replay record. This removes the
  assumption that no `.olean` in a certificate's closure skipped kernel checking (`docs/soundness.md`
  §5.5).

For tampered build state (outside §1.1), the defence is to do all three from a clean checkout.

`#asm_extern_info foo` prints the manifest of `foo` and the level its build directories show
(object-, image- or replay-checked, or stale when the files are not those of the current
manifest). It reads files only, and checks nothing.

**Declaring a routine.** `asm_extern def foo … := body implemented_by prog at "entry" proof p`
(`AsmExtern/Command.lean`) adds `foo.prototype := body`, `foo.prog := prog` (unless `prog` is a
name), `foo.spec`, stated as `Implements` or, when the signature needs it or `(profile := float)`
is given, `ImplementsFloat`, and `@[asm_extern foo.spec] def foo := foo.prototype`; `(stack := d)`
sets the budget. It only writes declarations, which the attribute checks as below.
`@[asm_extern foo_spec] def foo := P` requires `foo` to be defined as its
executable prototype: a constant `P` (or its eta-expansion), of a type with at least one
argument that is not a proof, of the types listed above (optionally borrowed, `@&`), and a result
of one of these types (the manual's "Supported signatures" has the table). `USize` and `ISize` are
accepted only when `System.Platform.numBits` is 64, and
its spec is about the zero extension to 64 bits (`Holds r x` is `r = x.toUInt64`), optionally
under the premise `System.Platform.numBits = 64` (see the limitations above). The certificate is about `foo`, and so about
`P`.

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
probe compiled under the library's flags confirming LP64 x86-64 Linux with a 64-bit `size_t`;
`System.Platform.numBits = 64` for Lake's runtime; none of `LEAN_CC`,
`CCC_OVERRIDE_OPTIONS`, `CPATH`, `C_INCLUDE_PATH`, `CPLUS_INCLUDE_PATH`, `OBJC_INCLUDE_PATH`,
`OBJCPLUS_INCLUDE_PATH`, `COMPILER_PATH`, `GCC_EXEC_PREFIX`, `LIBRARY_PATH`, `LEAN_AR` or
`LAKE_OVERRIDE_LEAN` (Lake must use the Lean installation it ships with, whose runtime it checks) set;
the package not `bootstrap := true` (which makes Lake compile its C against other headers);
`moreLeancArgs` drawn only from `-O0 -O1 -O2 -O3 -Os -g -g0 -fomit-frame-pointer
-fno-omit-frame-pointer`; and `weakLeancArgs`, `moreLinkArgs` and `weakLinkArgs` empty, on the
library, and on every package, library and executable of its own package and of the root package;
the image check applies the same check to the library of every module linked into the image, so
every package that contributes to an image is covered. The tools on `PATH` must be GNU `as`
and `ld`, and `llvm-objdump` and `llvm-readobj` from LLVM 15.

**The image check's cost.** `lake run asm_extern_imagecheck` recompiles every linked module's C
file and runs the reader on every linked module, then links once more: about 75 s for
`asm_extern_demo` (73 modules, most of them Kraken's) on a development machine, of which the
checker itself takes a few seconds.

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
lake run asm_extern_imagecheck asm_extern_demo && lake run asm_extern_replay --image asm_extern_demo
cd tests/downstream && lake build && lake exe downstream && lake run asm_extern_replay
cd tests/reader-fixture && ./run.sh   # the reader, facet and configuration fixtures
cd tests/image-fixture && ./run.sh    # the image check, binding, CET and override fixtures
scripts/audit.sh            # sorry, native evaluation, axioms, extern (after both builds above)
tests/audit/run.sh          # the audit rejects each of its negative fixtures
tests/abi/run.sh            # lean.h static assertions, and each one negated must fail
tests/tracking/run.sh       # offline tests of the dependency-tracking job (scripts/tracking.py)
```

## Licence

Apache 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
