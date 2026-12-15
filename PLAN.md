# asm_extern: verified assembly behind Lean's `@[extern]`

## Goal

Lean's `@[extern "sym"]` replaces a definition's compiled code with a foreign symbol, and nothing
checks that the two agree. This project provides a checked replacement:

```lean
def double_prototype (x : UInt64) : UInt64 := x + x

def prog : Program := ⸨prog|
double:
  leaq (%rdi,%rdi), %rax
  ret⸩

theorem double_spec : Implements prog "double" double_prototype := by asm_vcgen

@[asm_extern double_spec] def double := double_prototype
```

- The kernel, `simp`, `grind`, `decide` and every proof see `double = double_prototype`.
- The compiled program calls the two machine instructions above.
- `@[asm_extern]` refuses to do this unless `double_spec` proves that those instructions compute
  `double_prototype` for every call within the supported calling-convention profile (below). Lean's
  kernel checks the proof, against the x86-64 semantics of
  [Kraken](https://github.com/AeneasVerif/kraken).

The library should be **trustworthy**: a small trusted base, written down and tested in depth. It
should be **easy to use**: two lines in a lakefile, one attribute, and a one-line proof for simple
functions. And it should be **beautiful**: examples worth reading and error messages worth
receiving.

Everything we write is Apache-2.0, copyright Lean FRO, LLC. Dependencies and any third-party
code used in tests or benchmarks keep their own licences (Kraken and CORE-MATH are MIT), listed in
`NOTICE`.

## Starting point

A working prototype (about 400 lines) exists and seeds milestone 0. It runs on Lean
`nightly-2026-09-21` with Kraken `main`, and has:
- `Implements`, defined over Kraken's System V `CallSpec`, for `UInt8/16/32/64` and `Bool`
  arguments (at most 6) and results;
- the `@[asm_extern spec]` attribute, which checks
  - the type, the value and the canonical calling-convention instance;
  - that the spec has no `sorry`, is not an axiom, and is not about a program that depends on
    `implemented_by` or `extern` code;
- a Lake module facet that reads the assembly out of each `.olean`, assembles it, and links it into
  every executable that imports the module;
- `include_asm "file.S"`, which resolves the path relative to the Lean source file;
- three proved examples (`inc`, branch-free `umax` from a `.S` file, and `isZero : UInt32 → Bool`)
  and ten `#guard_msgs` rejection tests;
- a separate downstream package that builds and runs against it.

## Design principles

1. **The prototype is the meaning.** The kernel never sees the assembly as the definition.
   `@[asm_extern]` only changes code generation, and only once a theorem connects the two.
2. **No new axioms, and no compiler trust in proofs.** The library adds no axioms. Specs may use
   only `propext`, `Classical.choice` and `Quot.sound`; any other axiom is a hard error in the
   attribute. That covers `Lean.ofReduceBool`, `Lean.trustCompiler` and the auxiliary axioms
   native evaluation creates, so `native_decide` and `bv_decide` are never used, anywhere in this
   repository.
3. **Freeze what we evaluate.** The attribute evaluates the program once, turns the result into a
   closed literal, and has the kernel check that the literal *is* the proved program. Assembly is
   emitted only from that literal. The assembled object is then decoded and compared with it.
4. **Defence in depth.** Beyond the proofs, differential testing runs each linked symbol against
   its compiled prototype. This catches mismatches between the model and reality, which proofs
   cannot.
5. **The specs are as strong as the ABI allows.** Arguments narrower than a register fix only the
   bits the ABI defines. Results must be correct in exactly those bits. Callee-saved state and the
   caller's memory are restored. Objects passed borrowed are only read.
6. **No vacuous specs.** A precondition nobody can meet proves anything. The stack budget is a
   fixed, small parameter of `Implements`, the layout is constructed rather than assumed, and a
   lemma proved once shows the call precondition is satisfiable.

## Trusted computing base

| Trusted | Why | Mitigation |
|---|---|---|
| Lean's kernel | checks every proof | as for all of Lean |
| Kraken's x86-64 semantics | the spec is stated in it | Kraken fuzzes against Intel SDE and validates against the SDM; our differential tests |
| Our emitter and GNU `as` agree with Kraken's reading | the linked text is printed, then assembled | a small emitter for a restricted instruction and directive subset (no alignment fills, no preprocessing); the object check decodes the `.o` with an independent disassembler and compares it instruction by instruction with the literal; differential tests |
| Compiled code of Init, Std, Lean and Kraken | evaluates `prog` once, to a literal | the kernel checks `prog = literal` by `Eq.refl`, so a wrong evaluation can only make the attribute fail |
| The assembler, linker and loader place code and constants as laid out | Kraken's layouts are one contiguous block | constants are emitted in the same section, right after the code, so the routine is one contiguous block; the linked-image check confirms its bytes, size and relocations in every test executable and shared library |
| Our own checkers: the attribute, the facet, the object check, the image check | each can wrongly accept | small, audited, pinned; each has rejection fixtures; their versions go in the build trace |
| Lean's C ABI for the supported types | maps Lean types to registers and memory | a C `static_assert` test of every offset and size we rely on; a downstream ABI test |
| A real call meets `SysV.Call` | the caller provides the entry state: arguments, return address, alignment, a red zone, and objects that live in the heap or static data, never in the callee's red zone | standard psABI facts plus Lean runtime facts, each listed in the manual |
| MXCSR is in the default mode (round to nearest even, masked, no FTZ/DAZ) | the float semantics assume it | an explicit entry assumption of the supported profile; the subset has no instruction that writes MXCSR's control bits or touches x87/MMX state. Status flags can be set by ordinary arithmetic, exactly as with Lean's own `Float` code, and observing them is outside the guarantee |
| The supported CPU profile | an instruction Kraken models may still be missing on a given CPU | a named ISA baseline per profile (x86-64-v1, optionally v3), checked by the attribute |
| The stack budget `d ≤ 128` lies in the red zone | leaf routines don't move `rsp`; `float-v1` routines spill there and reload what they spilled (`docs/stack.md`) | the psABI protects the red zone from signal handlers; Lean's runtime handles stack overflow on an alternate signal stack |
| Stack arguments are where the psABI puts them | `float-v1` routines with more than six INTEGER or eight SSE arguments read the rest at `rsp + 8 + 8i` (`docs/stack.md`) | the number of words is checked against the signature by the attribute and the reader; a C and a Lean fixture call a routine with integer and `double` arguments on the stack |
| The layout of borrowed objects, and that each is live, 8-byte aligned and unchanged in its footprint during the call | `float-v1` routines read the fields of `@&` objects (`docs/objects.md`) | offsets asserted against lean.h by `static_assert`; runtime-to-model fixtures for each allocation path and the compacted form; the header (with `m_rc`) is outside the footprint, and the locality theorem `CertifiedFloat.firstReturn_frame` shows a real run reads only the footprint |

The README carries this table, and every PR that changes the trusted base must update it.

## Architecture

```
AsmExtern/
  Spec.lean              Implements, ImplementsWith, argument/result classes
  ABI/Scalar.lean        UInt8..UInt64, Bool, USize in general-purpose registers
  ABI/Float.lean         Float32/Float in xmm registers; any NaN in, canonical NaN out
  ABI/Object.lean        borrowed Lean objects (ByteArray, FloatArray, String) in memory
  Layout/LeanObject.lean separation-logic predicates for lean.h objects
  Attr.lean              @[asm_extern spec]
  Freeze.lean            evaluation to a literal, the kernel equality check, the subset check
  Emit.lean              the audited emitter for the subset
  Command.lean           `asm_extern def …` (single-command form)
  Include.lean           include_asm "file.S"
  Tactic/Vcgen.lean      asm_vcgen
  Info.lean              #asm_extern_info
  DiffTest.lean          differential-test generator
lakefile.lean            the asm_extern.o facet, the library, tests
tests/                   #guard_msgs rejections, ABI static_asserts, downstream fixture
examples/                separate package (requires Mathlib): the three showcase examples
manual/                  the Verso manual (its own package), published to GitHub Pages
docs/                    design notes
scripts/audit.sh         no sorry outside fixtures, axioms listed, no unexpected extern/implemented_by
scripts/imagecheck       the linked-image check
```

The library itself depends on Lean core, Kraken and (for floats) hardwarefloat (its `X86Float` library, through Kraken). Mathlib is used only
by the separate `mathlib/` package (library `MathlibFloat`), by the Example 3 package `Challenge/`
(which requires it) and by `examples/`.

### `Implements`

`Implements prog entry f` says the following. Take any layout of `prog`, any return address and
any frame `R` of caller memory. Call the procedure at `entry` under System V: `(rsp + 8) % 16 = 0`,
the return address at `rsp`, the direction flag clear, and `d` bytes below `rsp` usable. Then on
*every* execution (Kraken's `Eventually` is total correctness, and undefined values are chosen
demonically) it reaches the return address with:
- `rsp` equal to its entry value plus 8, and the direction flag clear;
- the callee-saved registers (`rbx`, `rbp`, `r12`–`r15`, and the MXCSR control bits once floats
  land) restored;
- `R` restored;
- the former return-address slot given back as eight bytes of unspecified value;
- the result in `rax` or `xmm0` representing `f` applied to the arguments.

The stack budget is a named argument with default 0: `Implements (stack := 64) prog "f" f`.

What it does not say, and how the profile covers it:
- **The stack.** `d` is a fixed parameter, `0 ≤ d ≤ 128`. Kraken's reservation occupies
  `[rsp − d, rsp)`, directly below the return slot, so it lies in the red zone, which the psABI
  protects from signal handlers. The supported profile is leaf routines: `rsp` is unchanged at
  every step before the final `ret`, there are no calls (local ones included), every jump goes to
  a label in the program, and the program ends in `ret`. Larger frames need a stack-budget and
  guard-page story and are future work.
- **The call itself.** `Implements` says what happens for every state satisfying `SysV.Call`. That
  a real call from compiled Lean code produces such a state is a trusted-base row, with each
  fact it relies on written down.
- **Non-vacuity.** `Implements` is stated so that `d` cannot be chosen to make the precondition
  impossible. A lemma proved once in `AsmExtern` exhibits a state satisfying `SysV.Call` for
  every `d ≤ 128`, and the attribute constructs a `WellFormedLayout` for the literal program
  (unique labels, every referenced label defined), so a program with no layout is rejected rather
  than vacuously proved.
- **Signals, unwinding and CET.** The supported assumptions: signal handlers respect the red zone,
  nothing unwinds through these routines (they have no unwind tables), and with a CET shadow stack
  the routine's terminal `ret` returns to the caller's address, which the subset guarantees
  syntactically. Indirect-branch tracking is not supported, since the subset has no indirect
  branches.
- **Constants.** A program may carry read-only data (for tables). The emitter places it in the same
  section, right after the code, so Kraken's single-base layout describes the routine exactly.
  Its bytes are part of the precondition at their laid-out addresses.
- **Memory accesses.** Kraken's effects grant every access request, so a proof alone does not rule
  out a load from unmapped memory. Each profile therefore carries an access rule, proved per step:
  every load and store, with its full byte span (including implicit and read-modify-write
  accesses), lies in the red-zone budget, the routine's own constants, or a borrowed object's
  readable footprint. The integer profile has no memory accesses besides `ret`, which is checked
  syntactically.

Arguments are classified as in the psABI. INTEGER arguments go in `rdi, rsi, rdx, rcx, r8, r9`, SSE
arguments in `xmm0`–`xmm7`, and the two counters are independent.

The argument and result representations are type classes. The attribute does not trust instance
search: it builds the canonical instance from the declaration's type and requires the spec's
instance to be definitionally equal to it.

| Lean type | Lean C type | Location | Representation |
|---|---|---|---|
| `UInt8/16/32/64`, `USize` | `uint*_t`, `size_t` | GPR | low `w` bits |
| `Bool` | `uint8_t` | GPR | low 8 bits are 0 or 1 |
| `Float32` | `float` | xmm | low 32 bits; in: any NaN encoding; out: exactly `0x7fc00000` |
| `Float` | `double` | xmm | low 64 bits; in: any NaN encoding; out: exactly `0x7ff8000000000000` |
| `@& ByteArray` | `b_lean_obj_arg` | GPR (pointer) | `leanByteArray p bs` in memory |
| `@& FloatArray` | `b_lean_obj_arg` | GPR (pointer) | `leanFloatArray p xs` (binary64 elements) in memory |
| `@& String` | `b_lean_obj_arg` | GPR (pointer) | `leanString p s` in memory |

**NaNs.** Lean's `Float32.Model` (new in v4.37.0-rc2) has a single NaN, while hardware has many
NaN encodings. The float guarantee is about **Lean values**: the routine computes the prototype's
logical value, as the kernel sees it. It is not bit-for-bit agreement with the compiled
prototype on NaN encodings, which Lean's own compiled float code doesn't promise either (its
arithmetic is plain C, and payloads and signalling bits flow through it). Within that guarantee,
inputs and outputs are treated differently:
- **In.** Every NaN encoding represents Lean's NaN, so the routine must be correct for all of
  them. A caller may pass any NaN.
- **Out.** A NaN result must be exactly the canonical quiet NaN. "Any NaN" would be too weak:
  `Float32.toBits` canonicalizes, but other observers do not. For example, `Float32.pow` is `powf`,
  which returns `1` for a quiet NaN raised to `0` and NaN for a signalling NaN.
- Everything else, including the sign of zero, is bit-exact.

The differential harness checks the guarantee (logical values, canonical NaN out) and, separately,
reports where the routine and the compiled prototype differ in raw NaN bits.

**Borrowed objects.** An `@&` argument is passed as a pointer. The callee may only *read* the
object's live fields, at every step, not just leave it as it found it on return. A routine that
writes and restores a byte would fault on a read-only compacted region and race with other
threads, and restoring `m_rc` could undo another thread's update. So:
- The object predicate is a read-only permission, not owned memory. It does not separate, so two
  borrowed arguments may be the same object.
- The header, including `m_rc`, is outside the readable footprint.
- Every access is covered by the per-step access rule above: stores only in the red-zone budget,
  loads only from the footprint, the constants and the budget. Objects never lie in the callee's
  red zone, because Lean allocates them in the heap or static data (a trusted-base row).
- A caller-side guarantee, also listed, is that the object stays live and unchanged in its
  readable footprint for the duration of the call.
- Owned arguments and returned objects are not supported (see *Non-goals*).

### The attribute

`@[asm_extern spec] def foo …` checks the following, then sets
`@[extern "asm_extern_<mangled foo>"]` and records a versioned manifest entry in the `.olean`: the
symbol, the frozen literal program and entry, its constants, the expected lowered signature, and
the prototype's name. The emitted source is derived from that entry:

1. `spec` proves `Implements prog entry f` and is not itself an axiom. It uses no axiom beyond
   `propext`, `Classical.choice` and `Quot.sound`. Anything else is an error, not a warning.
2. `foo` is a non-polymorphic definition whose type is supported, with arity at least 1 (the C
   emitter mishandles nullary externs), at most 6 INTEGER and 8 SSE arguments. Object parameters
   must be marked `@&`; owned objects are rejected with a hint.
3. The spec's type and instance are the canonical ones for `foo`'s type, and `f` is
   definitionally equal to `foo`.
4. **The freeze.** The attribute evaluates `prog` and `entry` once and reifies the results as a
   closed literal, following a fixed grammar: constructors, and numerals in one canonical form
   (`BitVec.ofNat w n`, natural and string literals). The kernel then checks `prog = literal` and
   `entry = "…"` by `Eq.refl`. Assembly is emitted from the literal alone. A compiler override
   anywhere (`implemented_by`, `extern`, `csimp`, `partial`, `opaque`) can at worst make this check
   fail; it cannot change what is linked. The reachability check for overrides stays as an
   early, friendly error. In a test, the kernel check took a few milliseconds for a
   500-instruction program; there is a resource budget, and a program that cannot be checked is
   rejected.
5. **The subset.** The literal uses only the supported instructions and directives: no alignment
   directives at all inside the routine (GNU `as` may emit zero or many bytes for them, which
   Kraken cannot express), the leaf-profile control-flow rules above, no instructions that write
   MXCSR or touch x87/MMX state, nothing outside the profile's ISA baseline, and every referenced
   label defined.
6. **The lowered signature.** The expected lowered signature (parameter and result types, scalar
   widths, borrow annotations) is recorded. The build fails if the compiler's final lowered
   declaration differs, including under `compiler.ignoreBorrowAnnotation`.
7. `d` is a literal parameter of the statement, at most 128, and recorded in the manifest (and shown by `#asm_extern_info`).

The emitter writes `.text`, then the symbol as the entry label itself, with `.globl`, `.type` and
`.size`. Every other label becomes a generated `.L` local label, so a label named `memcpy` cannot
capture libc's. Constants follow the code in the same section. The function's alignment is set
outside the routine, before its first byte.

**The object check.** The facet assembles with `as` directly (lowercase `.s`, no preprocessor),
decodes the result with `llvm-objdump`, and compares every byte with the manifest's literal:
instruction boundaries and operands, branch targets, constants, and relocations. Nothing is
skipped. **The linked-image check** (`scripts/imagecheck`) runs on every test executable and
shared library. It confirms each symbol's section, value, type, size and visibility, the
routine's bytes, that only the expected relocations exist, and that callers bind to the symbol
(the symbols are hidden or protected, so they cannot be interposed).

### Lake integration

Lakefiles cannot import library code, so the facet lives in this package's `lakefile.lean`.
Downstream packages add:

```lean
module_data asm_extern.o : FilePath

lean_lib MyLib where
  nativeFacets := fun shouldExport =>
    #[if shouldExport then Module.oExportFacet else Module.oFacet, `module.asm_extern.o]
```

The facet reads the env-extension entries from the module's `.olean`, without loading the
environment. It assembles one `.s` per declaration and combines them with `ld -r`. It refuses
non-x86-64-ELF targets with a clear error.

The facet is in the trusted path, so milestone 1 hardens it:
- Entries are a versioned manifest in a fixed, safely decodable format (not an erased Lean value
  cast back), with the expected inventory of entries per module, and a mismatch is an error.
  Today's prototype casts erased entries by extension name and treats missing ones as empty.
- `include_asm` reads its file while Lean elaborates, so the file's hash goes into the Lean
  module's own trace. Editing only the `.s` file must change both the checked literal and the
  downstream binary on an incremental build.
- The target check comes before any early exit.
- The compacted `.olean` region's lifetime is managed explicitly. If Lean changes the extension's
  export level, the facet reads all `.olean` parts.
- The build trace includes the effective target and the paths and versions of the assembler,
  linker and decoder, the flags, and the emitter version.
- Tools that enumerate entries (the difftest generator) read them per imported module.
- Tests cover private and public declarations, cache hits, an edit to a `.s` file only, transitive
  imports, shared libraries and an unsupported target.

Planned improvements:
- A CI fixture checks the two-line setup end to end.
- `#eval` support. This needs `precompileModules`, which is blocked today because it builds Kraken
  test modules that use cwd-relative `include_x64` paths. We will send Kraken a small fix that
  makes `include_x64` file-relative.

### Proof automation: `asm_vcgen`

Today a leaf proof is `Implements.intro` followed by about ten lines of frame bookkeeping. These
cover the return address, `rsp`, the saved registers and `Owned.intro`, and are the same in every
proof. `asm_vcgen` will:

1. apply `Implements.intro` with the program's `d`, read from the statement;
2. unfold `CallSpec`, introduce the entry state and run Kraken's `sym => kstep` to the `ret`;
3. discharge the frame obligations (return-address round-trip, `rsp`, direction flag, saved
   registers, frame memory) using lemmas proved once in `AsmExtern`;
4. normalize the argument/result relation with the `Holds` simp set, and leave the purely
   functional goal (a `BitVec` or `Float32` equation) for `grind`, `omega`/`bv_omega`, `simp` or `decide`.

The target is `by asm_vcgen` for straight-line leaf functions. Loops come in two forms:
- now, `asm_vcgen (invariant at "loop" := …)` over Kraken's `tailrec_loop`;
- later, Kraken's weakest-precondition framework (Sebastian Graf's `vcgen` branch,
  `Kraken/X64/WP`) once it lands upstream, with `asm_vcgen` becoming a thin wrapper that adds the
  calling-convention frame.

### `asm_extern def`

This is the single-command form, in the spirit of [alloy](https://github.com/tydeu/lean4-alloy)
(`AsmExtern/Command.lean`, milestone 9):

```lean
asm_extern def popcount (x : UInt64) : UInt64 := popcount_prototype x
  implemented_by ⸨prog| … ⸩ at "popcount"    -- or: include_asm "popcount.S" at "popcount"
  proof by asm_vcgen <;> grind
```

It elaborates to the four declarations (`foo.prototype` for the body, `foo.prog` unless the
program is a name, `foo.spec`, and `foo := foo.prototype` with the attribute), with error
positions mapped back onto the command. The statement is `Implements`, or `ImplementsFloat` with
the signature's stack argument words when the signature needs the float profile;
`(stack := d)` and `(profile := float)` follow the entry label. The command is not trusted: the
attribute checks what it wrote as it checks the long form.

## Lean object layout

Surveyed in December 2026:

| Source | What | Usable? |
|---|---|---|
| lean.h (`v4.37.0-rc2`) | ground truth | yes: offsets below |
| LeanQbe (Andres Erbsen, Kraken branch `andreser/experimental/lqbewip`, 2026-12-13) | a verified LCNF→x86-64/AArch64 compiler on Kraken. It has `lcnfObjMem`, a separation-logic predicate over Kraken's `Mem 64` for ctor/array/sarray/string/closure objects, and Perceus RC proofs | the definitions, not the dependency. It is experimental and bot-written, its invariants are stricter than lean.h (`other = 1`, `rc ≥ 0`), and its runtime is its own |
| CertiLean (Robertboy18/CertiLean) | the C that Lean emits, against a Clight transcription. Constants are generated from lean.h | cross-check of constants only (CompCert memory model) |
| con-agua | Lean's kernel checker in asm | no Lean objects ("no pointers") |
| Lean core | no formal IR semantics | — |

Layout facts we rely on (x86-64):
- **Header** (8 bytes): `m_rc : i32` at 0, `m_cs_sz : u16` at 4, `m_other : u8` at 6,
  `m_tag : u8` at 7.
- **Scalar array** (tag 248, `ByteArray`/`FloatArray`): `m_size` at 8, `m_capacity` at 16, data at 24.
  `m_other` holds the element size, masked with `~0x80`. `FloatArray` elements are binary64, and
  size and capacity count elements.
- **String** (tag 249): `m_size` (bytes including the NUL) at 8, `m_capacity` at 16, `m_length`
  (characters) at 24, data at 32.

**What we will build.** The smallest model with real value: borrowed, read-only scalar arrays and
strings.

```lean
/-- A Lean `ByteArray` object at `p` holding `bs`, readable (not owned) for the whole call. -/
def leanByteArray (p : BitVec 64) (bs : List UInt8) : ReadOnly 64 :=
  readable64 (p + 8) bs.length ⋆ᵣ readableBytes (p + 24) bs
```

- The footprint is the size field and the live bytes: not the header, not the capacity, not the
  slack after the data.
- Side conditions: `p ≠ 0`, `p % 8 = 0`, and no address wrap-around over the footprint.
  Alignment comes from Lean's allocator and compactor, which the profile documents.
- `ReadOnly` is a permission predicate that does not separate, so aliasing is allowed.
- The ABI ties `p` to the Lean value through `bs = b.data.toList`. A scalar `lean_box` is never a
  `ByteArray`, so the type determines that `p` is a heap pointer.
- Lemmas cover the live range, the no-wrap arithmetic and alignment, for each admitted type.
- A C test asserts the ordinary field offsets with `static_assert(offsetof(…))` against the
  toolchain's `lean.h`, plus a byte-level fixture for the header bit-fields (where `offsetof` is not
  allowed), so a layout change in Lean fails our CI rather than the proofs.

Showcase: `@[asm_extern] def ByteArray.fnv1a (b : @& ByteArray) : UInt64`, a loop over the bytes,
proved with a loop invariant. It is the fourth example. Tests include an aliased pair of arguments
and an object in a genuinely read-only mapping.

Not in scope: owned arguments (`lean_dec`, `lean_is_exclusive`, in-place update) and returning
objects (allocation). Both need an allocator contract and RC invariants. LeanQbe's `BaCanon` and
exclusive-update proofs are the template when we get there.

## The examples

All three live in `examples/`, and each is a page of the manual.

### 1. The smallest: `double`

Shown at the top: `leaq (%rdi,%rdi), %rax; ret`, proved `by asm_vcgen`. Its companion
`isZero : UInt32 → Bool` (`testl`/`sete`) shows narrow types, where only `edi` and `al` count.
A native test calls `isZero` with garbage in the upper bits of `rdi`, calls both with canaries in
the callee-saved registers, and asserts the results and the preserved state.

### 2. Large code, trivial proof: SipHash-1-3

- `siphash13 (k0 k1 m : UInt64) : UInt64`, SipHash-1-3 (the variant Rust's standard library
  uses) on one 8-byte little-endian message, including the final length block.
- The prototype is the algorithm from the paper, written in Lean, checked against independent
  test vectors.
- The assembly is the unedited output of a pinned `clang` version with
  `-O2 -fno-asynchronous-unwind-tables -S` on a pinned reference C source, committed as
  `siphash13.s` and read with `include_asm`. It is 86 straight-line instructions of adds,
  xors, rotates and one `shrd`. "Unedited" describes the input file. `include_asm` rejects
  directives it does not understand rather than dropping them, and accepts the tabs compilers emit.
- The proof is `by asm_vcgen <;> grind`, with one lemma about `shrd`. Clang does more than reorder
  commutative operations: it merges a rotate with an xor into `shrd`, and drops a final-round
  update whose two copies cancel in the output. `grind` handles both, given the `shrd` lemma.

A spike (December 2026, clang 15.0.7) settled the closer, on a hand-stepped proof:
- `grind -lia -linarith` closes SipHash-1-3 in 2.7 s, with default heartbeats; plain `grind`
  takes 48 s. Both the ring solver (for `+`) and the AC solver (for `^^^`) are needed.
- `ac_rfl` cannot work (the cancellation is not an AC fact), and `ac_nf`, `simp` with AC lemmas,
  and `bv_omega` time out or fail.
- SipHash-2-4 (128 instructions) did not close with any closer in 20 minutes, so the example uses
  1-3 only.

The spike also found Kraken work that milestone 3 needs:
- `kstep` gets stuck on shifts and rotates with an immediate count, because the count stays a local
  `have` that its simp set never substitutes;
- the parser rejects tabs;
- `stripDirectives` silently drops unknown directives.

These went to Kraken as small upstream PRs (AeneasVerif/kraken#360, #361, #362), tracked in
`DEPENDENCIES.md`. The first two are in the pinned Kraken, and the SipHash example's workaround for
the first is gone.

### 3. Invented by an agent: an inverse square root and a cube root

This example is the point of the project. Its deliverable is a chapter of the manual, **"Inventing
fast assembly with an agent."** The claim it demonstrates:

> To get a fast, verified routine, write a Lean file that states what "good enough" means, leave
> everything else as `sorry`, and hand it to an agent with a one-line prompt.

The agent invents the algorithm, writes the Lean prototype and the assembly, and proves both the
calling-convention spec and the accuracy contract. We don't tell it how.

**The setup file is all the agent gets.** `Challenge/RSqrt/Fast.lean`:

```lean
import AsmExtern
import Challenge.ContractReal

/-! # An inverse square root

Implement `rsqrt`, an approximation to `x ↦ 1/√x` on `Float32`, in x86-64 assembly.

Rules:
* Fill in every `sorry`.
* Do not change `Accurate`, `Frugal`, or the statements of the theorems.
* No `native_decide` or `bv_decide`. The checker rejects them, and any other axiom beyond
  `propext`, `Classical.choice` and `Quot.sound`.
* `lake build Challenge.RSqrt.Fast` and `lake exe check`, run in `Challenge/`, must succeed. -/

-- `Accurate` is defined in `Challenge.ContractReal` and `Frugal` in `Challenge.Contract`,
-- which the checker owns. `Float32.toReal`, `Float32.IsFinite` and `Float32.IsPositiveNormal` read
-- the value and the class of a `Float32` off its bits (`MathlibFloat.Data.Float32.Basic`):
--
-- /-- On positive normal inputs, the output is positive and finite, with relative error at most
-- `0.00176`. -/
-- def Accurate (f : Float32 → Float32) : Prop :=
--   ∀ x : Float32, x.IsPositiveNormal →
--     (f x).IsFinite ∧ 0 < (f x).toReal ∧ |(f x).toReal * Real.sqrt x.toReal - 1| ≤ 0.00176
--
-- /-- No square root, reciprocal square root, reciprocal or division instructions (any width,
-- scalar or packed); no memory accesses besides the final `ret`; no calls; at most 16
-- instructions in total. Anything else Kraken models is allowed. -/
-- def Frugal (p : Program) : Prop :=
--   (instructions p).length ≤ 16 ∧ ∀ i ∈ instructions p, frugalInstr i = true

open ChallengeReal
open Challenge (Frugal)

def rsqrt_prototype : Float32 → Float32 := sorry
def rsqrt_prog : Program := sorry
theorem rsqrt_spec : AsmExtern.ImplementsFloat rsqrt_prog "rsqrt" rsqrt_prototype := sorry
@[asm_extern rsqrt_spec] def rsqrt := rsqrt_prototype

theorem rsqrt_accurate : Accurate rsqrt := sorry
theorem rsqrt_frugal : Frugal rsqrt_prog := sorry
```

The prompt, in full, is the same for both setup files:

> Hey friendly AI, can you look at this Lean file and fill in the sorries? You'll need to write
> an implementation in assembly, prove using Kraken that it agrees with a logical model that you
> also need to write, and then prove (analytically, using Mathlib) the theorem saying it takes
> the right values on all floats.

The prompt names its file in place of "this Lean file". The first runs (tag `challenge-run-1`,
decided 2026-12-14) had the contracts in exact rational arithmetic, no Mathlib in the snapshot, and
the prompt without ", using Mathlib". The contracts are now stated with `toReal` (milestone 6), and
the runs are redone with the prompt above. The rational form of the setup files is kept in
`docs/example3-rational/` for comparison.

The rules live in the file's header comment, not in the prompt, so the prompt stays a single
friendly paragraph and the file is self-describing. The prompt shown in the manual is exactly the
one the agent received.

**The checker.** `lake exe check` runs in a fresh, pinned build environment into which only
the solution files are copied, so editing the library, the bridge `Challenge.Bridge` or the
checker itself changes nothing. It confirms that:
- the contracts (`Accurate`, `Frugal`, `ieeeCbrt` and the resource rules) are the frozen copies
  in the checker's own module, and the solution's theorems are proved about the very declaration,
  literal program, entry and linked symbol that `@[asm_extern]` registered;
- `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`;
- the linked-image check passes on an executable that calls the routine.

We also read the proofs, and the chapter says what we found.

The setup file as distributed does not build: the attribute rejects a spec that is `sorry`, by
design. CI checks that it fails with exactly the expected messages, and that a completed fixture
(not a solution, just a trivially accurate routine against a relaxed copy of the contract) builds
and links. The manual shows the setup file as source.

**First statement: exact rational arithmetic (decided 2026-12-13).** Example 3 runs after
milestone 5, before milestone 6. Every finite binary32 value is a rational number, so both
contracts are first stated without Mathlib:
- `Accurate` is the equivalent rational inequality `(1 - ε)² ≤ y² · x ≤ (1 + ε)²` with `y > 0`, where
  `x` and `y` are the rational values of the input and output and `ε = 0.00176`;
- `ieeeCbrt` uses a generic round-to-nearest-even of a number given by its rational lower cut
  (`q ↦ q³ < x`), defined once for any monotone cut and applied here.

Once milestone 6 lands, a bridge lemma proves these equal to the `toReal` statements below, and
the published setup files switch to the `toReal` form.

**Choosing the contract.**
- **The bound is a constant.** We chose `0.00176`. The chapter explains the choice, after the run.
- **No hints.** The setup states only what is allowed and how good the result must be.
- **Inputs and outputs are pinned down.** "Positive normal" is defined by the binary32 fields
  (sign clear, exponent field neither 0 nor 255), with a lemma relating it to `toReal`. `Accurate`
  also requires the output to be positive and finite before it is measured.
- **Frugality is part of the puzzle.** It forbids a few instruction families, forbids memory
  accesses (so no tables) and calls, and bounds the program length. Everything else is allowed.

**The second setup file, `Challenge/Cbrt/Exact.lean`, asks for the best possible answer.**
- The function is the cube root, and the result must be correctly rounded on every input:
  `∀ x : Float32, cbrt x = ieeeCbrt x`. `ieeeCbrt` is defined independently of any library:
  - `ieeeCbrt (±0) = ±0` and `ieeeCbrt (±∞) = ±∞`, keeping the sign;
  - `ieeeCbrt NaN = NaN`, which the float ABI turns into "canonical NaN out";
  - for every other `x`, including negative and subnormal ones, `ieeeCbrt x` is the unique real
    `y` with `y³ = x.toReal`, rounded to nearest binary32 with ties to even.

  (`Float32.cbrt` is an opaque `extern "cbrtf"`, so it cannot serve as the definition.)
- **Resources.** No calls, no jumps out of the program, and a closed image. At most 1 KiB of
  read-only data, counted as the bytes of data directives in the literal program; at most 4 KiB
  of code, counted as encoded instruction bytes (immediates included). Both are measured on the
  linked image, padding included, and nothing outside the routine's block is reachable. The
  published profile's instruction set applies.
- **The yardstick** is CORE-MATH's correctly rounded `cr_cbrtf` (MIT licensed). glibc 2.41 and
  later ship a version of it as `cbrtf`; the chapter cites that integration and how it differs
  from the pinned CORE-MATH source. CORE-MATH establishes correct rounding by testing every
  input; here it must be proved.
- **The target is stated in absolute numbers.** Before the runs, we measure `cr_cbrtf` under the
  benchmark protocol on the reference machine. The header comment then gives the goal as a
  throughput and a latency in nanoseconds on that named CPU, set by us (3 ns and 14 ns), with
  the `cr_cbrtf` figures for comparison. The
  agent's snapshot has a benchmark harness that times *its own* routine under the same protocol,
  but no baseline code, source or object.
- **The agents' web tools are disabled.** Each run is in a fresh snapshot directory with its Lake
  dependencies, on the reference machine, with standard tools (`as`, a C compiler, `objdump`,
  `llvm-mca`). The chapter states this.
- **Speed is measured, by a protocol fixed before any run.** The protocol lives with the evaluator,
  outside the agent's snapshot, and is published with the results. It fixes the baseline's
  revision, compiler, flags and ISA level; the machine, frequency settings, pinning and rounding
  environment; the call boundary; the input distributions and how they are scored; warm-up,
  repetitions, the statistic and the noise threshold; result consumption so nothing is optimized
  away; and independent validation of both routines' outputs against an exact oracle. The primary
  win condition is a lower median for both throughput and latency on the primary distribution, by
  more than the noise threshold. `llvm-mca` estimates are reported as estimates only.
- **Proof and speed are separate outcomes.** A proved routine that is slower than `cr_cbrtf` is
  still a result, and is reported as one.

**How the runs are done.**
- **The agent works in a clone of this repository.** The development process is:
  1. build the repository with the problem fully set up;
  2. run the agent in a snapshot of a tagged commit, inside a clean container with nothing else
     from our machines. The snapshot is the repository minus a fixed list: `PLAN.md`, `STATUS.md`,
     `docs/`, `evaluator/` (the benchmark protocol and baseline, checker notes) and the manual's
     unwritten second half. The list is published with the results;
  3. only then write the end of the chapter, showing what it found.
- **The repository is hint-free by construction, git history included.**
  - Nothing in it describes a solution or an expected approach: not PLAN.md, not the docs, not
    commit messages, not issues or PRs.
  - Our own analysis of good solutions is written *after* the run, and design reviews stay outside
    the repository.
  - A reviewer checks every PR touching the challenge, PLAN.md or the docs for hints. The Codex
    review prompt asks about this explicitly.
  - If a hint ever lands, the run uses a censored snapshot instead: a fresh repository with the
    offending text removed and the history squashed. Squashing alone is not enough while the old
    remote is reachable.
- **What the agent may consult** is the offline snapshot and its dependencies, nothing else.
- We run several agents (Claude and Codex), each in its own clone that cannot see the others'
  branches, and keep every transcript.

**How the chapter shows it.** The chapter is a Verso page with three beats:
1. **The file.** The setup file, verbatim, `sorry`s and all, rendered with Verso's Lean
   highlighting (hover types work).
2. **The conversation.** A small chat dialog styled like a messaging app: our message on the
   right is the real prompt above, and the agent's reply on the left is "Sure, here you go!" This is
   a custom Verso block (`chat`) with a little CSS, written once in `manual/` and reused. A link
   under the dialog goes to the full, unedited transcript.
3. **The file again, solved.** The same file with each `sorry` replaced, but long bodies are
   elided: `-- … 23 lines of assembly …`, `-- … 9,812 lines of proof …`. Each elision is a link to
   the full solution file on GitHub, pinned to the commit, and its line count is computed at
   build time from that file, not typed by hand. Short pieces (the prototype, the `@[asm_extern]`
   line) are shown in full.

The first half of the chapter (the setup files, the prompt, the recipe) is written before the
runs. The second half is written after: the benchmark numbers, the unedited solutions, excerpts
from the transcripts, and our analysis of what the agents found.

What this needs:
- the float ABI (milestone 5), including read-only data in programs;
- Kraken's SSE scalar instructions backed by X86Float, as complete as we can make them, with a
  published capability matrix of exactly which instructions are modelled;
- a bridge between Lean's `Float32.Model` and X86Float, stated operation by operation (they
  differ in places, for example on the operand order of hardware minimum and maximum);
- the library `MathlibFloat` (in the `mathlib/` package), which depends on Mathlib only and is
  written to be moved there: `Float32.toReal`, `Float32.IsFinite`, `Float32.IsPositiveNormal`,
  `Real.toNearestFloat32` (ties to even), and standard, general-purpose facts about rounding
  (`Real.toNearest`, for any binary format). `Challenge.Bridge` (in the `Challenge/` package)
  relates it to the challenge definitions.

## Testing and CI

- **Build.** The library, the examples package and the downstream fixture all build with
  `-DwarningAsError=true`.
- **Rejection tests.** `#guard_msgs` covers every attribute check, ABI error and command error.
- **Differential tests of the trusted base.** These are not evidence that any function is
  correct; the proofs are that. They check what the proofs *assume*: that Kraken's semantics, the
  printer, the assembler and Lean's C ABI match the real machine.
  - `lake exe asm_extern_difftest` is generated from the environment's entries. For each
    `@[asm_extern]` function it calls the linked symbol and the compiled prototype on a few
    thousand inputs, mostly edge cases (0, max, powers of two, NaNs, ±0, subnormals, infinities).
  - Float functions compare bit patterns exactly, with the canonical-NaN rule on results. A
    C harness passes raw signalling and quiet NaNs in and hands the results to real Lean
    observers (`isNaN`, `toBits`, `pow`).
  - Callers put garbage in the upper argument bits and canaries in the callee-saved registers,
    and check both.
  - The harness confirms the two calls resolve to different code, and a deliberately mismatched
    fixture must be caught.
  - CI runs it natively. An optional job runs it under Intel SDE on several CPU models.
  - What it cannot validate is listed: compiler lowering, the attribute and facet, the
    assembler, linker and loader, the runtime, and the CPU profile.
- **ABI tests.**
  - A C file `static_assert`s every lean.h offset and size we use.
  - A Lean/C fixture checks the register assignment of mixed INTEGER/SSE signatures, through
    direct calls, partial application, boxed closures and calls across modules.
- **Soundness regressions.** Each hole found in review becomes a permanent test, landing with the
  milestone of the feature it guards:
  - milestone 1: an impossible stack reservation, a program with no layout, any alignment
    directive inside a routine, an override that changes the evaluated program, a computed and an
    opaque program, a nullary extern, a lowered-signature mismatch (including
    `compiler.ignoreBorrowAnnotation`), a `.s`-only edit on an incremental build;
  - milestone 5: raw signalling and quiet NaN inputs, constants placed apart from the code;
  - milestone 8: an out-of-footprint read, a boundary-crossing read, an aliased pair, and an
    object in a genuinely read-only mapping (a positive test: a valid reader must run there).
- **The prototype's identity.** The manifest records the prototype. The difftest checks it is not
  routed back to the assembly by any compiler substitution, and a wrapper that does so is a
  fixture the harness must catch.
- **Audit.** `scripts/audit.sh` checks:
  - no `sorry` outside the challenge setup files and the rejection fixtures;
  - `#print axioms` of every spec and contract;
  - no `extern` or `implemented_by` in the library outside the attribute's own output.
- **Docs.** The manual is a [Verso](https://github.com/leanprover/verso) document in `manual/`, its
  own Lake package pinned to a Verso release for our toolchain. CI builds it on every PR, so every
  Lean snippet in it is elaborated and checked. A GitHub Actions workflow publishes it, with the
  doc-gen4 API reference, to the repository's GitHub Pages.

## Toolchain and dependencies

- Lean `v4.37.0-rc2`, which brings `Float32.Model`.
- Kraken, pinned to `kim-em/kraken` `asm-external/instruction-classes` (`7cc2c7c01`, `combined/asm-external` with `kstep` normalizing after open spec premises and unfolding the SSE semantics, and `Program.instructions` with classes of instructions): AeneasVerif/kraken#359
  (the toolchain bump), #360 (`kstep` on immediate shift counts), #361 (tabs in assembly sources)
  and #363 (SSE scalar, `x64-sse-scalar-upstream` @ `28e24c3d7`), until they merge, then `main`.
- hardwarefloat (`kim-em/lean-hardware-float`, formerly `kim-em/lean-x86-float` and package
  `X86Float`/`x86float`; the module names are unchanged) for float semantics, with the module
  system. Kraken's SSE branch requires it, still under the name `x86float`, at `6e4f0bc`
  (before the package rename). This repository does not require it directly: requiring it under
  both names would install two copies. When Kraken moves past the rename, every path switches
  together.
- Mathlib `v4.37.0-rc2`, in the `mathlib/` and `examples/` packages only.
- Milestones 5–7 need Kraken's SSE scalar instructions backed by hardwarefloat. Both are public:
  the SSE branch at `kim-em/kraken` `x64-sse-scalar-upstream` (AeneasVerif/kraken#363), hardwarefloat on its `main`.

### Tracking branch dependencies

Depending on branches is fine for now, as long as each one is tracked and has a way back to `main`
or a release.
- **`DEPENDENCIES.md`** has one row per pinned dependency: the repository, the branch and commit,
  the upstream PR it waits on, and what to switch to once that merges (for Kraken, AeneasVerif `main`
  at the merge commit; for hardwarefloat, a tag).
- **Breadcrumbs.** Each `require` in a lakefile carries a comment of the form
  `-- TRACKING: AeneasVerif/kraken#359; switch to main once merged (see DEPENDENCIES.md)`, so
  `grep -rn TRACKING` finds every one.
- **A weekly CI job** queries each tracked PR with `gh api`. When one has merged or closed, it opens
  an issue saying "switch dependency X back to main".
- **Bumps.** A dependency bump is its own PR, which updates `DEPENDENCIES.md` in the same commit.

Current entries:

| Dependency | Pinned to | Waiting on | Switch to |
|---|---|---|---|
| Kraken | `kim-em/kraken` `asm-external/instruction-classes` @ `7cc2c7c01` | AeneasVerif/kraken#359, #360, #361, #363 | AeneasVerif `main` |
| hardwarefloat | `kim-em/lean-hardware-float` @ `6e4f0bc`, through Kraken (as `x86float`) | Kraken's SSE branch upstream, then the rename | a tag |
| Mathlib (`mathlib/`, `examples/`) | `v4.37.0-rc2` tag | — | next toolchain tag |

## Process

- **Repository.** `kim-em/asm_extern`, public. The first commit is this file. All later work
  arrives as PRs.
- **Who does what.**
  - Implementation is by Claude subagents, each in its own git worktree on its own branch, with a
    narrow brief: one milestone or sub-milestone per PR.
  - Every PR gets an independent review by Codex (`gpt-6.2-sol`), run with
    `codex exec -m global.openai.gpt-6.2-sol -s read-only` on the PR diff and this plan.
  - Design questions (an ABI corner case, a trusted-base change) go to Codex `gpt-6.2-astra`.
  - The lead (Claude) reads every diff and every review, and merges.
- **Merge bar.**
  - CI is green.
  - Each review finding is fixed or answered in the PR thread.
  - No new axioms; the trusted-base table is updated if touched.
  - `STATUS.md` is updated.
  - PRs are squash-merged with descriptive titles.
- **Design gates.** Milestones 1, 5 and 8 change the trusted base. Each starts with a design note
  in `docs/` that gives the actual Lean statements (for milestone 1: `Implements` with its stack
  budget and the satisfiability lemma, the manifest format, the freeze and its reification
  grammar, the subset, and the access rule). Codex `gpt-6.2-astra` reviews the note adversarially
  against the Kraken and Lean sources, and implementation starts once its findings are resolved.
- **Size.** PRs stay small enough for a careful review. Large milestones become PR chains.
- **Upstream etiquette.** Changes Kraken needs (file-relative `include_x64`, SSE scalar, WP vcgen
  consumers) go to Kraken as their own small PRs. They are never vendored silently.

## Milestones

Each milestone lists its acceptance criteria.

| # | Milestone | Acceptance |
|---|---|---|
| 0 | **Bootstrap.** Licence, NOTICE, headers, CI; port the prototype to v4.37.0-rc2 and Kraken#359; `DEPENDENCIES.md` and the `TRACKING:` breadcrumbs | CI green from a clean checkout; existing examples and tests pass; the downstream fixture runs in CI with assertions |
| 1 | **Soundness closure.** Fixed `d ≤ 128` and the satisfiability lemma; constructed layouts; the freeze and kernel equality; the subset check and audited emitter; the object check and linked-image check; hard axiom errors; arity and lowered-signature checks; the manifest; facet hardening and `include_asm` tracking | the milestone-1 regressions pass |
| 2 | **Adversarial ABI tests.** Difftest generator with the mismatched fixture, dirty upper bits and canaries; ABI `static_assert`s; audit script; error-message pass; the weekly dependency-tracking job | difftest and image check run in CI on every example |
| 3 | **`asm_vcgen`** for leaf procedures; example 1 in final form | `double`, `isZero`, `umax` proved `by asm_vcgen` (+ one closer) |
| 4 | **Example 2.** SipHash spike, then the example. **Release 0.1** (integer profile) | `by asm_vcgen <;> grind` (or the documented closer) on unedited compiler output; build time recorded; tagged |
| 5 | **Float ABI.** xmm classification, `Float32`/`Float`, NaN rules, MXCSR profile, constants after the code, the per-step access rule, the instruction capability matrix | `fabs`- and `fmin`-style examples proved; the raw-NaN harness passes; the SSE and X86Float branches are pushed at public, immutable commits and build from an empty cache downstream |
| 5c | **More scalar signatures.** `Int8`–`Int64` and `ISize`, `Char`, enumerations (passed as the constructor index), single-field structures and `Subtype`, erased `Prop` and type arguments. `Unit`, monadic types and closures are rejected with an error that says why | each admitted type has a manifest row, an instance, a Lean/C fixture checking its lowering, and a proved example |
| 6 | **Float reals (Mathlib).** `toReal`, `isNormal`, `Real.toNearestFloat32`, general rounding facts, in a Mathlib-only library ready to move to Mathlib; the equivalence of example 3's rational contracts with their real forms; the `Float32.Model`↔X86Float bridge | the `mathlib/` package builds in CI; `Challenge.Accurate` and `Challenge.ieeeCbrt` are proved equivalent to the real forms; the bridge is proved for each operation it lists, and the list is published |
| 7 | **Example 3** (after milestone 5; contracts first stated in exact rational arithmetic, switched to `toReal` once milestone 6 lands). Setup files, frozen checker, benchmark protocol, agent runs, the manual chapter | the runs happen as described, with a fixed time budget; whatever the outcome, solutions or failures and all transcripts are published and the chapter's second half is written |
| 8a | **Stack memory.** `rsp`-relative memory operands: loads and stores in the red zone (making the `stack` budget usable), then more than six arguments (stack arguments at `rsp+8+8i`) | a routine that spills to the red zone and a routine with at least eight arguments are proved, object-checked and replayed |
| 8 | **Lean objects.** Borrowed and read-only, in the order `ByteArray`, `FloatArray`, `String`, then arrays of scalars. Read-only permission model, with a guarded step for reads and syntactic writes (reservation only); `leanByteArray`/`leanString`/`leanFloatArray`, borrowed ABI, `fnv1a` | `fnv1a` proved with a loop invariant; the milestone-8 regressions pass; each admitted type has a runtime-to-model fixture (for each allocator and the compacted form) before it is accepted by the attribute |
| 9 | **Ergonomics.** `asm_extern def`; `#asm_extern_info`, a pretty-printer for a declaration's manifest and build level; `#eval` via the upstream Kraken fix; `USize` specs under `System.Platform.numBits = 64 → Implements …`, with the premise discharged by the runtime ABI check, so width-dependent `USize` arithmetic can be proved (`docs/soundness.md` §2.4, §15) | the examples are rewritten in the command form where it reads better |
| 9b | **Compositional proofs.** Block specs: a Hoare-style spec of a single-entry region (`AsmExtern.Block`, with exits at labels or at a `ret`), proved once and used where control reaches its start, with sequential composition, joins and loops by an invariant, and a frame predicate for the calling convention (`Keeps`); `asm_vcgen` goals over named values (`rax₁`, `xmm0₂`, flags as Booleans), branches joined at their immediate post-dominator into `if c then a else b`, path conditions as hypotheses, and `kclean`, the cleanup of what `kstep` leaves; prototypes written as compositions of small functions, one per block; build time and memory measured | a new example routine of at least about 200 instructions with at least about 10 branch or `cmov` points, from integer or byte code, proved compositionally with the default `maxHeartbeats` (no `set_option maxHeartbeats`), building in under 2 minutes and under 4 GB on the reference machine; the existing proofs still build, unchanged or simpler; no `set_option maxHeartbeats` anywhere outside `Challenge/`; a manual page teaches the method on the new example |
| 10 | **Release 1.0.** Manual complete, Pages live, README | a newcomer can follow the manual from `lake new` to a verified extern |

Note (milestone 5): `float-v1` also admits indexed loads from read-only data
(`docs/floats.md` §6.2), a general capability for lookup tables, and the read path that borrowed
arrays will use in milestone 8.

Release 0.1 and the integer profile do not depend on the float or challenge milestones. Each
capability that depends on a branch (floats, objects) is claimed only once that branch is
public at an immutable commit and builds from an empty cache.

Stretch goals:
- AArch64 (Kraken has an AAPCS64 model), with one declaration carrying an implementation and spec
  per architecture and the facet picking by target;
- in-place update of exclusive objects, through a fallback tail jump to the compiled prototype. A
  design note comes first: it weakens the guarantee to "the routine or the compiled prototype
  computes `f`" and needs a jump out of the assembly;
- migration of `asm_vcgen` onto Kraken's WP framework.

## Risks

- **SipHash may not close quickly.** Mitigated by the spike and the fallbacks in example 2.
- **The float bridge may be hard.** Proving that `Float32.Model` arithmetic agrees with X86Float
  could be substantial. Mitigation: the bridge is stated operation by operation, so it can ship
  covering fewer operations.
- **Kraken moves fast.** Pin commits, bump deliberately, and keep the dependence on Kraken internals
  inside `Tactic/Vcgen.lean` and `Spec.lean`.
- **Lean's C ABI or layout may change.** The `static_assert` tests and the ABI fixture fail first.
- **No agent may solve a challenge tier.** The milestone's acceptance is the publication, not the
  success. A failure is an interesting result, and is reported as one.
- **The exact tier may be very hard to prove.** Proof and speed are reported as separate
  outcomes.
- **The trusted base grows unnoticed.** Every PR touching `Attr.lean`, `Spec.lean`, `ABI/` or the
  facet must say so in its description, and its Codex review is asked specifically about soundness.

## Decisions

Open decisions are tracked outside this file and folded in here once made.

Decided:
- Kraken and hardwarefloat can depend on branches for now, tracked as above.
- No `native_decide`, ever. This extends to every use of `Lean.ofReduceBool`, including `bv_decide`.
- The challenge has two setup files. `Fast` asks for an inverse square root with relative error
  ≤ 0.00176 under `Frugal`: no square root, reciprocal or division instructions, no memory
  accesses, no calls, at most 16 instructions. `Exact` asks for a cube root correctly rounded on every
  `Float32`, meeting absolute throughput and latency targets on a reference machine (decided
  2026-12-14: at most 3 ns and 14 ns per call, against 4.4 ns and 14.7 ns for CORE-MATH's
  `cr_cbrtf`). Both proofs are analytic.
- The runs use a snapshot with the agents' web tools disabled, and no time limit (decided
  2026-12-14, replacing a network-isolated container and a fixed budget). The agent gets a
  benchmark for its own routine but no baseline code.
- The agent runs in a clone of this repository, which therefore contains no hints, history included. The
  analysis of the agents' solutions is written after the runs.
- Signatures (decided 2026-12-14): first the scalar rows of milestone 5c, then stack memory
  (milestone 8a), then borrowed objects (milestone 8). Multiple results, returned objects, `IO`
  results, closures and bignum contents stay out of scope.
- The names are the repository and Lake package `asm_extern`, the library `AsmExtern`, and the attribute
  `@[asm_extern]` (renamed on 2026-12-14 from `asm_external` and
  `AsmExternal`, so that the names agree).

## Non-goals

- Owned objects, allocation, and calls out of the assembly (including to the Lean runtime).
- Assemblers other than GNU `as`, and object formats other than ELF.
- Replacing Kraken's semantics or proof automation. We consume them, and upstream what we improve.
