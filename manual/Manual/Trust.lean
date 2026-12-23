/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual
import Manual.Imports

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "What is checked, and what you trust" =>
%%%
tag := "trust"
file := "trust"
%%%

```lean -show
open Kraken.X64 Kraken.X64.Stack AsmExtern
```

The guarantee for a verified routine depends on each step from the theorem to the bytes the CPU
runs.
This chapter describes those steps: what each build step checks, what the guarantee says, which
mistakes and adversaries it is designed against, and which components you trust.

# The three build levels

There are three levels of assurance, each including the one before.

## Object-checked: `lake build`

```
lake build
```

It does the following:

 * The attribute checks the proof, freezes the program into a literal that the kernel confirms
   is the proved program, checks that it is in the supported subset, and stores a certificate
   about that literal.
 * A _reader_, run once per library, checks that the build is in the
   {ref "supported-configuration"}[supported configuration] (Lean's C backend, an x86-64 Linux
   target, no C or link flags outside an allowlist), reads the compiled modules, and audits
   every certificate: its type, its axioms, the declaration's signature as the compiler will
   lower it, and the C prototype Lean emits for it.
   The attribute's own axiom check sees only the axioms Lean can resolve during elaboration, so a
   non-standard axiom inside a proof imported from a `module` is caught by the reader, on that
   build, rather than by the attribute.
 * For every routine, the facet prints assembly from the certified literal, assembles it with GNU
   `as`, decodes the object file with LLVM's disassembler, and compares it, instruction by
   instruction, with the literal. A misprinted or misassembled routine fails the build.
   The object may contain no relocation, with one exception: if the routine's record names a
   fallback symbol `asm_extern__fallback_<decl>`, the literal's one direct `jmp` to that
   symbol leaves the program, and the object has exactly one relocation, `R_X86_64_PLT32` against
   the undefined fallback symbol at that jump's 4-byte displacement, with addend −4.

Nothing is cached.
Every build re-runs these checks, so no record left over from an earlier build counts as evidence.
These checks do not cover the final executable.
`lake build` and `lake exe` use Lake's own link, which is not checked.

## Image-checked: `lake run asm_extern_imagecheck`

```
lake run asm_extern_imagecheck my_exe     # or LIB:shared for a shared library
```

This performs the link itself, then checks the result. Besides Lean's runtime, it links only
Lean modules' C objects and the facets' aggregates
({ref "link-inputs"}[What a checked link may contain]).
It recompiles every linked module's C file and requires the result to be byte-identical to the
object that was linked, and it reads the linker's map, input trace and symbol trace.
Then, for every routine, it requires the bytes at the routine's symbol, in a single executable,
non-writable segment, to be exactly the checked bytes, with no relocation writing into them, and
every reference to the routine to come from checked callers in the same image.
For a routine with a fallback symbol, the 4 bytes of the relocated displacement are the linker's.
They must make the jump land on the address of the fallback symbol's single definition in the
image. That definition must be the one in the C object of the module that declares the routine:
no other link input defines the symbol, the linker's symbol trace shows that object's definition
and no other (no `--defsym` or linker-script assignment), and the link map places that object's
section of the symbol at that address. A jump through a PLT stub, as in a shared library whose fallback symbol is
preemptible, lands elsewhere and is rejected, and so is any dynamic relocation that names the
fallback symbol.

The checked image is written to
`.lake/build/asm_extern/image/exe/<package>/<name>/elf/<name>`, next to its record `image.json`.
Ship that copy instead of Lake's.
This is the level at which the guarantee below holds.

## Replay-checked: `lake run asm_extern_replay --image`

```
lake run asm_extern_replay --image my_exe
```

This re-runs Lean's kernel on everything each certificate of that image depends on, in a fresh
process per module, against the pinned base modules (`Init`, `Std`, `Lean`, `Kraken`,
`LeanObjectModel` and `AsmExtern`), and checks the axioms again.
It removes the assumption that every `.olean` file in the build was produced with kernel checking
on.
Its record, `replay.json`, sits next to `image.json`.

For the strongest assurance, do all three in a fresh checkout, from a clean build.

## Which level a routine has: `#asm_extern_info`

```
#asm_extern_info MyLib.myXor
```

in a file that imports the routine's module, opened in the editor or run with
`lake lean File.lean`, prints what the attribute recorded for `myXor`: its module, symbol, ISA
and capabilities, signature and C prototype, stack budget and stack argument words, entry label,
prototype, spec, certificate and `include_asm` inputs, and the assembly the build emits.
It then reports the build level that the build directories show: _object-checked_ if the facet's
evidence for the symbol is there and matches the recorded source and program, _image-checked_ if
an image record that is newer than the object lists the routine with its certificate, and
_replay-checked_ if that image's replay record is newer still.
It reads the files only, to tell you which commands have been run since the routine last changed;
it checks nothing, and the build does not use it.

# The guarantee

Informally, for an image that passed the image check:

:::paragraph
_When native code in the same executable or shared library calls the routine's symbol in the
standard way, with a return address outside the routine, the CPU runs exactly the bytes that were
checked, and a kernel-checked theorem, in Kraken's model of x86-64, proves that those bytes return
to the caller with the Lean definition's value in `rax`._
:::

For an {ref "in-place"}[in-place routine], the theorem proves something weaker about its
bytes, and the sentence becomes:

:::paragraph
_… the CPU runs exactly the bytes that were checked, and either they return to the caller with
the Lean definition's value, or they transfer to Lean's compiled code for the definition's
prototype with the call intact._
:::

The second case runs what a program without the attribute would have run for the call: the
wrapper that the attribute defines, whose body is the prototype, compiled by Lean's compiler, and
entered with the caller's arguments, return address and ownership. The image check requires the
jump to land on that wrapper's definition. So the fallback adds no trust beyond Lean's compiler,
the C compiler and the runtime, which the caller of the routine already relies on.

"In the standard way" is a precise list, the {ref "call-profile"}[call profile]: among other
things, an aligned stack, a usable red zone and stack frame, a clear direction flag, no unwinding
through the routine, a caller compiled by Lean's C backend in the supported configuration, the
default MXCSR control bits, and a CET shadow stack, if active, that agrees with the return slot.
The guarantee also assumes that no other code in the process rewrites the routine's bytes at run
time. A call made with less stack left than the routine's stack budget stops the process at the
guard below the stack, as any stack overflow does, instead of returning.

The guarantee is limited in two ways:

 * It is about calls to the routine's _symbol_. Which Lean calls of `foo` compile to such a call is
   up to Lean's compiler, exactly as for any compiled Lean code: a `@[csimp]` lemma or
   `@[implemented_by]` in a later module can redirect them.
 * It is about the model. Kraken's semantics is trusted to describe the hardware.

# The threat model

The checks are designed against these mistakes and adversaries, and no others.

*In scope*:

 * arbitrary Lean source, in your package and in every package it depends on (lakefiles
   excluded), including hand-written declarations, extern registrations and environment entries
   ({ref "extern-names"}[Extern and export names] says what the reader requires of them);
 * lakefile settings made by mistake that leave the supported configuration, such as extra C or
   link flags or another backend: these are caught;
 * stale or partial build state from earlier genuine builds, including restores from Lake's
   artifact cache.

*Out of scope*:

 * files in `.lake` written by anything other than Lake and the facets, such as a substituted
   checker executable or a hand-written `.olean` or C file with a matching hash;
 * lakefile code written to subvert the checks, such as a package that stands in for
   `asm_extern` or a replaced facet;
 * files modified while a build is running.

A writer of `.lake` or a malicious lakefile could replace the final binary anyway.
The defence against tampered build state is a clean build from source in a fresh checkout,
followed by the image check and `lake run asm_extern_replay --image`.

# What you trust
%%%
tag := "what-you-trust"
%%%

The guarantee rests on the following trusted components and assumptions:

:::table +header
*
  * Trusted
  * Why
*
  * Lean's kernel
  * It checks every proof and every declaration the attribute generates, and, in a replay, each
    certificate's closure again.
*
  * Kraken's x86-64 semantics
  * The spec is stated in it. The semantics of the SSE scalar instructions, of the bitwise `ps`
    and `pd` forms, of `pcmpeqb` and `pmovmskb`, and of `bsf` and `bsr` with a zero source are
    commits of the pinned fork that are not upstream yet (`DEPENDENCIES.md`).
*
  * `lean_object_model`'s model of Lean objects
  * The specs of object arguments are stated in it: the library `LeanObjectModel` of
    kim-em/lean-object-model, at the commit `DEPENDENCIES.md` pins, defines a heap of Lean
    objects, its byte encoding as the runtime lays it out ({name}`LeanObjectModel.EncodesView`),
    what it means for an object to be a {name}`ByteArray`, {name}`FloatArray`, {name}`String` or
    {name}`Array`, and the assertion `p ⇝[A; view] x` ({name}`LeanObjectModel.ValueAt`), at an
    address profile `A`, that {name}`ByteArray.At` and the other object facts are. Replay, with or without an image, pins it
    as it pins Kraken and rejects a `LeanObjectModel` module other than the pinned one, and the
    audit checks the axioms of its theorems.
*
  * Provenance of `.olean` files
  * Every contributing `.olean` was produced with kernel checking on. A replay reduces this to
    the pinned modules.
*
  * The elaborating process while the program is evaluated
  * The freeze runs the program's compiled code once. A wrong value is rejected by the kernel, but
    a corrupted process could store an unchecked declaration, which replay re-checks.
*
  * The code that decodes the certified literal
  * {name}`AsmExtern.unreifyProgram`, and the compiled code of Init, Std, Lean and Kraken that runs
    the reader and the object checker.
*
  * GNU `as` and `ld`
  * `as` assembles the printed source, but its output is compared with the literal; `ld -r`
    combines the objects, and the result is compared with the checked objects.
*
  * The toolchain's linker (LLD) and the dynamic loader
  * The image check reads the link's map and traces and checks the image's bytes, symbols,
    segments and relocations, but trusts the loader to map the file as its headers say.
    In particular, it requires each routine's address in the file to be a multiple of 16, and
    trusts the loader to keep that alignment by mapping each segment at a page-aligned offset
    from that address, as the constants of `movaps`, `movapd`, `movdqa` and `pcmpeqb` need.
    For a fallback jump, it trusts LLD's map and symbol trace to describe where the fallback
    symbol's definition came from and where it was placed.
*
  * The toolchain's C compiler
  * It compiles the callers. The image check requires each caller object to be its deterministic
    recompilation, but trusts that the code passes the right registers.
*
  * LLVM 15's `llvm-objdump` and `llvm-readobj`
  * They decode each routine's object for the object check.
*
  * This package's checkers
  * The attribute, the facets, the reader, the object checker, the image check and the replay
    could each wrongly accept.
*
  * Lean's compiler, including its call-site substitutions
  * It decides which Lean calls of `foo` become calls of the assembly.
*
  * Lean's C ABI for the supported types
  * It maps arguments and results to registers, and a borrowed {name}`ByteArray`, {name}`FloatArray`,
    {name}`String` or array of scalars to a pointer to an object laid out as in `lean.h`: its size at
    offset 8 and its elements from offset 24 (for a {name}`FloatArray`, binary64 values stored
    little-endian; for a {name}`String`, the number of characters at offset 24 and the bytes from
    offset 32; for an {name}`Array`, one word per element, `2 * x + 1` for a {name}`UInt8` or {name}`UInt32` and a
    pointer to a box holding the value at offset 8 for a {name}`UInt64` or {name}`Float`). The offsets
    are asserted against the toolchain's `lean.h`, and the runtime's objects are compared with the
    model by fixtures.
*
  * A {name}`String` object holds well-formed UTF-8, and its stored lengths are right
  * Lean's runtime keeps this invariant and Lean's own code relies on it ({name}`String.length` reads
    the stored number of characters). The fixtures check it for the runtime's constructors, for
    strings built by Lean code and for compacted strings
    ({ref "borrowed-objects"}[Why the borrowed-object assumptions hold]).
*
  * A borrowed object is live, 8-byte aligned and unchanged during the call
  * The call precondition describes the object's size field and bytes, not its header, as part
    of the caller's memory, and the postcondition requires them unchanged. The header's reference
    count may change during the call. A run in the whole process's memory reads only what the run
    in the object's bytes reads ({name}`AsmExtern.Certified.firstReturn_frame`), and that run reads
    only the reservation, the return slot, the stack arguments, the constants and the object's
    bytes ({name}`AsmExtern.Certified.firstReturn_footprint`), so the header is never read
    ({ref "borrowed-objects"}[Why the borrowed-object assumptions hold]). The guard of an
    in-place routine reads the count of its owned argument once, as its first instruction.
*
  * An owned argument with count 1 has no other reference, and no borrowed argument of the same
    call is the same object
  * The spec of an {ref "in-place"}[in-place routine] separates the owned array's data from the
    caller's frame and the borrowed arguments when the count is 1, and the caller must establish
    that separation. In `lean_object_model` it follows from {name}`LeanObjectModel.Uniq.sole` and
    the compiler premise {name}`LeanObjectModel.BorrowKept`, which Lean's RC pass maintains by
    incrementing an argument that is passed both owned and borrowed
    (`src/Lean/Compiler/LCNF/ExplicitRC.lean:454-472` at `v4.38.0-rc2`). The runtime's own
    in-place updates rely on the same premise (`src/runtime/object.cpp:2347-2350` at
    `v4.38.0-rc2`). Compiled aliasing callers are tested
    ({ref "in-place-objects"}[Why the in-place assumptions hold]).
*
  * No other code in the image writes the routine's bytes at run time
  * The image check shows what the file maps, not what the process does later: any FFI or C linked
    into the image could patch the routine. Lean source adds C only through inline extern
    patterns, which are filtered ({ref "extern-names"}[Extern and export names]).
*
  * If a gate's flag byte is nonzero, the CPU has the features of the routine's capability set,
    and they stay present for the life of the process
  * A routine with `mulx`, `adcx` or `adox` rows is an in-place routine that reads its flag before
    any of them, and leaves through the fallback, running none of them, when the flag is 0 at
    entry ({name}`AsmExtern.CertifiedInPlace.gate_closed`); `@[asm_extern]` and the reader admit
    these rows only in in-place routines. The flag object `AsmExtern.CpuFlags`, which every image
    linking `AsmExtern` links once, defines the flags in zero-filled memory. They are set from
    `cpuid` leaf 7 when the image is initialized; until then they are 0. The image check requires
    the flag object's bytes, its initializer, the initializer's place in `.init_array`, and each
    gate's reference to its flag. It trusts the initializer, whose fixed bytes are GNU `as`'s
    output for `AsmExtern.CpuFlags.source` and are not proved, to store the right bits of `cpuid`;
    `cpuid` to report the features; and that no other code in the process writes the flags, as
    for the routine's bytes above. A process moved to a CPU without the features after the flags
    are set (by a virtual machine's live migration, or a checkpoint restored elsewhere) faults with
    `SIGILL` at the first such row, since these encodings raise `#UD` there, rather than computing
    a wrong result.
*
  * A real call meets Kraken's {name}`SysV.Call`
  * The call precondition assumes it, including that the `d` bytes below `rsp` (the stack
    budget, at most 4096, one guard page) are usable by the callee and keep what it stores there
    until it returns, and that arguments passed on the stack are in the words above the return
    address, as the System V ABI places them. A real stack keeps only what lies above the current
    `rsp - 128`, the red zone; the profile's frame rules make that enough
    ({ref "call-profile"}[The call profile]).
:::

The object facts are stated at the address profile
{name}`LeanObjectModel.AddrProfile.x86_64_4level`, so every object footprint lies in
`[0, 2 ^ 47)`, the lower half of the canonical addresses of x86-64 with four-level paging. In
Kraken's semantics a load or store at an address that Kraken's memory does not hold is a
`nonmem_load` or `nonmem_store` effect, which {name}`Kraken.Effects.All` maps to `False`, so a
proved run makes no such access. The access rule limits a run to the object footprints, the
stack reservation (with the return slot and the stack arguments) and the constants
({name}`AsmExtern.Certified.firstReturn_footprint`), so every byte that a proved run touches lies
in one of those spans. Linear Address Masking leaves an address with bits 47 to 63 clear
unchanged, so the guarantee needs no assumption about the LAM mode. It does assume that the stack
and the loaded image are at canonical lower-half addresses, where Linux places them, and that no
byte of an admitted span is also mapped at a second address.

Each admitted instruction's behaviour is cited to the Intel SDM and AMD APM in
`AsmExtern/Access/Rows.lean` (the integer rows) and `AsmExtern/Access/ReadRows.lean` (the SSE and
SSE2 rows); those manuals are trusted.

The table does not include the assembly printer (a misprinted object fails the object check),
the subset check (the kernel evaluates it), or the proof automation (the kernel checks the
proofs).

# Testing the assumptions: the difftest

Kraken's semantics, `as`, Lean's C ABI and Lean's compiler are trusted, not proved.
`lake exe asm_extern_difftest` tests them end to end on this repository's routines, those of the
tests and the examples, and CI runs it. The command `asm_extern_difftest_main`
(`AsmExternDifftest/Generate.lean`) generates the harness from the manifest of every
`@[asm_extern]` routine in the environment of the file that contains it. For each routine it draws
a few thousand inputs, mostly edge cases (zero, the largest values, powers of two and their
neighbours, both zeros, subnormals, infinities, signalling and quiet NaNs, objects with sizes on
both sides of word, vector and allocator boundaries), and compares the routine with its compiled
prototype:

 * The routine is called through a trampoline that puts garbage in the bits of each argument
   register above the argument, in the unused argument registers and in the rest of a stack
   argument's word, and random canaries in `rbx`, `rbp` and `r12`–`r15`. After the call it checks
   the canaries, `rsp`, the direction flag, the MXCSR and x87 control bits and the x87 stack.
 * An integer result is compared in its low bits, and a {name}`Float32` or {name}`Float` result
   bit for bit, where a NaN that the prototype returns stands for the canonical NaN. A float
   argument reaches the routine as the bits drawn, and the prototype as the value they denote.
 * While the prototype runs, the routine's first byte is `int3`, so a prototype whose compiled
   code reaches the routine, through a `@[csimp]` lemma or `@[implemented_by]` added after the
   attribute, stops the test instead of having the routine compared with itself.
 * An input on which an erased hypothesis, or the invariant of a structure argument, does not
   hold is skipped.

`lake exe asm_extern_difftest --self-test` checks the trampoline on functions that each break one
of these rules. To test the routines of another package, give an executable a root that imports
their modules and `AsmExternDifftest.Generate` and contains `asm_extern_difftest_main`; the library
`AsmExternDifftest` links the trampoline into it.

The difftest is evidence, not part of the guarantee: it rewrites the routine's first byte while it
runs, and its executable links the trampoline, so the image check would not accept it. It does not
test each instruction separately; a routine's inputs only reach the instructions on its own paths.
