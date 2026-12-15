<!-- Copyright (c) 2026 Lean FRO, LLC. Released under Apache 2.0 license as described in the file LICENSE. -->

# Milestone 1 design note: soundness closure

Status: draft, for the milestone-1 design gate (PLAN.md, *Process → Design gates*). Nothing here is
implemented yet. This revision addresses the first adversarial review and its confirmation pass.
Once accepted, this note is the specification that the milestone-1 PRs implement. §17 splits the
milestone into ordered PRs and states the claim each one earns. Every item that is still open is
an obligation of a named PR (§15).

Scope: the **integer profile** only. Its arguments and results are `UInt8`, `UInt16`, `UInt32`,
`UInt64`, `Bool` and `USize`, all in general-purpose registers. Its routines are leaf routines with
no memory operands. Floats (milestone 5) and borrowed objects (milestone 8) change this note
where marked, and get their own design notes (`docs/floats.md`, `docs/objects.md`).

Sources. Line numbers refer to:
- this repository at `8cc9d42` (`main` after milestone 0);
- Kraken at the pinned commit `75260379d` (`kim-em:bump/v4.37.0-rc2`);
- Lean `v4.37.0-rc2` (`src/lean/...`, Lake under `src/lean/lake/Lake/...`).

Snippets marked **[elaborated]** were type-checked against Lean `v4.37.0-rc2` and Kraken
`75260379d`, in a scratch Lake project that is not part of this PR. That project imports a
**predecessor** of this repository's library (package `AsmExtern`, with the same `SysVScalar`,
`Holds`, `SysVFn` and `argRegs` definitions), not this repository's library. §16 lists
exactly what was checked, against which artifact. Snippets marked **[statement]** were elaborated
with `sorry` proofs. Unmarked snippets are specifications that have not been elaborated.

---

## 1. What milestone 1 closes, and what it guarantees

| Hole in milestone 0 | Where | Closed by |
|---|---|---|
| `Implements` is `∃ d, …`, with no bound on `d`. A `d` near `2^64` makes the reservation overlap the return slot, so the precondition is unsatisfiable and any program "implements" anything | `AsmExtern/Spec.lean:76-85` | §2: `d` is a named argument with `d ≤ 128` inside the statement. §3: a satisfiability lemma |
| `∀ [WellFormedLayout prog]` is vacuous when `prog` has duplicate labels (no such instance exists) | `Spec.lean:78`, Kraken `Layout.lean:104-106` | §4: the attribute constructs the layout in the kernel |
| The linked text is `toATT prog`, computed by compiled code | `AsmExtern/Attr.lean:162-163` | §5: the freeze, a kernel-checked `prog = literal`. §8–9: the object is checked against the literal in the kernel-checked certificate |
| `toATT` prints `.align` (from `nopalign`) and `nop n`, and prints every program label as a raw assembler name (`l:`, `PrintATT.lean:186`). A label or branch target is then resolved by `as`/`ld`, not by Kraken: a jump to an undefined label becomes a reference to an outside symbol. The attribute exports the routine through `.globl sym` and `.set sym, entry` | Kraken `X64/PrintATT.lean:131-139, 183-193`; `Attr.lean:112-121` | §6: the subset. §9: our own emitter with `.L` labels |
| Non-standard axioms only warn | `Attr.lean:150-157` | §12: a hard error |
| Kernel checking can be skipped: `addDecl` passes `!debug.skipKernelTC` to the kernel (`AddDecl.lean:27-38`), and a proof added that way has no axiom to detect | Lean | §5.1: forced checking for the generated declarations. §5.5: a replay of each certificate's closure against the pinned trusted modules |
| No arity-0 check (the C backend declares a nullary extern as a variable) | `Attr.lean:139-141`; Lean `Compiler/LCNF/EmitC.lean:495-498` | §10 |
| No check of the compiler's lowered signature | — | §10 |
| No check of which binary calls the routine, or how | — | §3.4 (configuration), §9.4 (binding) |
| The facet casts erased entries with `unsafeCast`, treats a missing extension as "no entries", and exits early before the target check | `lakefile.lean:43-45, 57-62` | §8, §11 |
| `include_asm` silently drops every line that starts with `.` and has no `:`, including alignment and data directives | `AsmExtern/Include.lean:36`, Kraken `Parser.lean:84-87` | §11 |
| `include_asm` files are not tracked by Lake | `Include.lean` | §11 |

**The milestone-1 guarantee.** Let `@[asm_extern spec] def foo := P` be accepted, with symbol
`S`. Consider a final ELF executable or shared library built by Lake in the supported
configuration (§3.4), whose image check passed (§9.3). Then:

> if the routine's section `.text.S` is retained in the image (not garbage-collected, §9.3), the
> bytes at `S` are the checked routine, and **every execution of the routine, entered through a
> native transfer to `S` that meets the call profile (B1–B13, §3.3), with a return address outside
> the routine's section `[S, S + size)`, runs to its first `ret`, returns to the caller's
> continuation, and leaves in `rax` the representation of `P` applied to the arguments it was
> entered with**, under the trusted-base rows of §14. A routine whose section was discarded has no
> bytes in the image, and the image check requires that nothing surviving into the final image
references it (§9.3).

The guarantee assumes the integrity of the image's own code at run time: no other code in the
image (or loaded into its process) writes to the routine's bytes, or to the relocations and
pointers through which a transfer reaches `S`. The image check shows what the file maps; it
cannot show what the process does later. Any code that runs in the image can change it, for
example a C constructor that calls `mprotect` and rewrites the routine, reached through plain
`@[extern "mprotect"]` FFI or C linked into the image. What *is* closed is the route by which a
Lean source file could add such C to a caller without it being visible as C: an inline extern
pattern must pass a token and parenthesis filter (§8.3; not a C parser), so it cannot add
file-scope code or name a routine in pieces, and the image check reads every link input's symbol
tables (§9.3). An expression the filter allows can still call a function with side effects, which
is the case of FFI above. Run-time integrity of the image's code is a
row of the trusted base (§14).

The guarantee is about transfers to `S`. It does **not** claim that every source-level call of
`foo` executes `S`. Which Lean calls compile to a transfer to `S` is Lean compiler behaviour:
`@[csimp]` lemmas registered by any later module, `@[implemented_by]` elsewhere, specialisation and
inlining all decide it, and the confirmation review showed a downstream `@[csimp]` equality,
proved by `rfl`, redirecting a caller to a different function. That behaviour is trusted exactly
as it is for all compiled Lean code (§14). The checks on `foo` and `P` at declaration time (§12,
check 6) are hygiene: they keep the obvious redirections out of the defining module, and they are
not part of the guarantee.

Builds come in three levels, and the manual names them:
- *object-checked*: the facet ran, with the reader. The object matches the certified literal of a
  certificate that passed the reader's audit (§8.3, §9.2);
- *image-checked*: in addition, the final image passed §9.3. The guarantee above is stated at this
  level;
- *replay-checked*: in addition, `lake run asm_extern_replay` re-ran kernel type checking on the
  closure of exactly the certificates in that image's inventory, against the pinned trusted
  modules (§5.5). This removes one specific trust: that no contributing `.olean` skipped kernel
  checking. It does not authenticate the meaning of the specification beyond that (§5.5).

Out of scope for milestone 1, and diagnosed where detectable (§9.4): transfers from another ELF
component (another shared library, including the dynlibs of precompiled modules), indirect entry
under IBT, the interpreter, and Lake's LLVM backend.

### 1.1 Threat model

The checks are designed against these mistakes and adversaries, and no others.

**In scope.**
- Arbitrary Lean source in the root package and in every downstream package, lakefiles excluded.
  Source may write declarations, extern registrations, inline extern patterns and
  environment-extension entries by hand (fixture 8b's final-signature cases replace the
  compiler's own entry), in the audited libraries and in the modules they import.
- Lakefile settings made by mistake that leave the supported configuration (§3.4): C and link
  flags (including those of a sibling library without the facet), the backend, `bootstrap`, a
  target named like one of this package's executables, a root package that is itself named
  `asm_extern`. The
  configuration checks are for these: they catch an unsupported configuration, not a malicious
  one.
- Stale or partial build state left by genuine earlier builds, of any version of the source,
  including Lake's restores of such builds from its artifact cache.

**Out of scope.**
- Files in `.lake` written by anything other than Lake and this package's facets. Such a writer can
  replace the final binary anyway. In particular: tampering with the checker binaries (a
  substituted `asm_extern_read` or `asm_extern_objcheck` in `.lake`) or with Lake's configuration
  cache (a substituted `lakefile.olean`); a hand-written C file whose matching Lake hash was written too
  (for example one that keeps the expected prototype line in an inactive preprocessor branch); and
  `.olean` parts of different generations whose Lake hashes each match. (Genuine Lake builds
  rebuild a module's dependents, so the last cannot arise from them. The replay-checked level
  (§5.5) is the defence: replay re-type-checks each certificate's closure against the modules it
  pins.)
- Lakefile code written to subvert the checks: rebinding facets or packages, for example a
  dependency that redefines `library_facet asm_extern.read`, a `require` that makes another
  package stand in for `asm_extern`, or a replaced facet in the workspace's facet registry; or
  code run at configure time that rewrites build files. A lakefile is arbitrary Lean code run at
  configure time, and could equally replace the final binary.
- A process that modifies files *while* a build runs, including code a lakefile runs concurrently
  with the facets.

**Backstop.** Against tampered build state, the defence is a clean build from source in a fresh
checkout, followed by `lake run asm_extern_replay`. Nothing in this design detects tampering with
`.lake` in general.

**Defence in depth.** Several checks also catch some out-of-scope tampering, and are kept as defence
in depth without a claim that they do so in general: the digest and identity fields that bind each
module's records to the inventory, the object checker's snapshot of the bytes it checks, the
facet's re-hash of each member before `ld -r`, and the check of each `.olean` part and C file
against the hash Lake recorded for its build result. Fixtures exist for those that an in-scope
cause can reach; the rest are not isolated by a fixture.

What this means for the implementation (PR 1e):
- No check result is cached. The `asm_extern.read` and `asm_extern.o` facets run their checks on
  every build: the configuration, the reader, the assembly, the object check and the aggregate
  check. Nothing a previous build left in `.lake` is used as evidence, so a stale or partial
  record, evidence file, member record or aggregate is simply regenerated.
- Lean's own build products (`.olean` parts, the C file) are used as Lake reports them, after
  checking each against the hash Lake recorded for that build result. The reader's audit applies to
  what it reads (§8.3), and the provenance of `.olean` files is a trusted-base row (§14), which
  replay (§5.5) reduces. The C prototype check (§10, part 3) compares the line that Lean's C
  backend writes for the routine; the rest of the caller's C is the image check's (§3.4:
  recompilation of caller objects).
- The checkers are this package's executables, found in this package (not by workspace-wide
  name, which would pick a same-named target of the root package by mistake), and the environment
  variables and Lake options that change the C compiler's behaviour or include path outside the
  checked arguments are rejected (§3.4).

---

## 2. `Implements`

### 2.1 Definition [elaborated]

The argument and result classes (`SysVScalar`, `Holds`, `SysVFn`, `argRegs`) stay as in
`AsmExtern/Spec.lean:42-72`. `USize` is added in §2.4. Only the top-level statement changes.

```lean
namespace AsmExtern

/-- The largest stack budget of the supported (leaf, red-zone) profile. -/
def maxStack : Nat := 128

/-- The procedure at `entry` in `prog`, called under System V with exactly `d` bytes of
reservation below the return-address slot, computes `f`. -/
def ImplementsWith {α : Type} [SysVFn α] (d : Nat) (prog : Program) (entry : Kraken.Label)
    (f : α) : Prop :=
  ∃ h : entry ∈ Kraken.Program.labels prog,
    ∀ [WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64),
      CallSpec prog entry ra
        (fun t => SysV.Call d R ra t)
        (fun t s => SysV.Ret d R ra t s ∧ SysVFn.Spec f (argRegs t) s.regs.rax) h

/-- The procedure at `entry` in `prog` implements `f` under System V, using at most
`stack ≤ 128` bytes below the return-address slot. -/
def Implements {α : Type} [SysVFn α] (prog : Program) (entry : Kraken.Label) (f : α)
    (stack : Nat := 0) : Prop :=
  stack ≤ maxStack ∧ ImplementsWith stack prog entry f

theorem Implements.intro {α : Type} [SysVFn α] {prog : Program} {entry : Kraken.Label} {f : α}
    {stack : Nat} (hd : stack ≤ maxStack := by decide)
    (h : entry ∈ Kraken.Program.labels prog := by decide)
    (spec : ∀ [WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64),
      CallSpec prog entry ra (fun t => SysV.Call stack R ra t)
        (fun t s => SysV.Ret stack R ra t s ∧ SysVFn.Spec f (argRegs t) s.regs.rax) h) :
    Implements prog entry f stack :=
  ⟨hd, h, spec⟩
```

The stack budget is the *last* explicit parameter, with a default. That is what makes both
spellings work: `Implements prog "f" f` means `stack = 0`, and `Implements (stack := 64) prog "f" f`
sets it by name. If the optional parameter came first, the positional `prog` would be taken as
the budget. Both of these elaborate:

```lean
example (p : Program) (f : UInt64 → UInt64) : Implements p "f" f = Implements p "f" f 0 := rfl
example (p : Program) (f : UInt64 → UInt64) :
    Implements (stack := 64) p "f" f = (64 ≤ maxStack ∧ ImplementsWith 64 p "f" f) := rfl
```

**Why a conjunct and not a bounded type.** `(stack : Fin 129)` would also work. We use `Nat` with
the bound as a conjunct for three reasons. Numerals stay plain `Nat` literals. `Kraken.X64.SysV.Call`
takes a `Nat`, so no coercion appears in proof states. And the bound is discharged by `decide` in
`Implements.intro`. Either way, a proof of `Implements … 200` is impossible, and the attribute
never accepts `ImplementsWith` (§12, check 1).

**The recorded budget.** After `instantiateMVars`, the `stack` argument of the spec's type must be
a raw literal `n` or exactly `@OfNat.ofNat Nat n (instOfNatNat n)`, with `n` a raw literal. Any
other instance (a user `OfNat Nat` instance could denote a different value) is rejected with a
located error. That syntactic check only produces the early message. The guard is the kernel: the
certificate (§5.1) is stated with the raw literal `n`, which is also what the manifest records, and
the kernel checks that the spec's type is definitionally equal to it.

### 2.2 The postcondition, spelled out

Unfolding Kraken's definitions (`Kraken/OmniSemantics.lean:17-25, 73-85, 111-121`,
`Kraken/X64/OmniSemantics.lean:43-47`, `Kraken/X64/SysV.lean:24-38`,
`Kraken/X64/Stack.lean:33-40`, `Kraken/Stack.lean:24-25, 60`), `Implements prog entry f d` says:

> For every well-formed layout of `prog` (any start address, any positive size for each
> instruction), every frame predicate `R`, every return address `ra`, and every state `t` with
> - `t.regs.rsp % 16 = 8`,
> - `t.df = false`,
> - `t.dmem` exactly the disjoint union of the eight bytes of `ra` at `rsp`, `d` owned bytes at
>   `[rsp − d, rsp)`, and a part satisfying `R`,
>
> execution from the entry label reaches, on **every** path (`Eventually` is inductive, so every
> path is finite, and `Effects.All` quantifies over every value of `undefined`), a state `s` with
> `s.pc = ra` and
> - `s.regs.rsp = t.regs.rsp + 8`,
> - `s.df = false`,
> - `rbx, rbp, r12, r13, r14, r15` equal to their values in `t` (`SysV.SavedRegs`),
> - `s.dmem` exactly the disjoint union of eight bytes of *some* value at `rsp`
>   (`Owned 8 rsp`: the former return slot, contents unspecified), `d` owned bytes at
>   `[rsp − d, rsp)`, and a part satisfying the **same** `R`,
> - `SysVFn.Spec f (argRegs t) s.regs.rax`: for every Lean value `xᵢ` whose representation is
>   in the low bits of the `i`-th argument register, the low bits of `rax` represent
>   `f x₁ … xₙ` (`Spec.lean:54-69`).

Consequences that matter for soundness:
- A load or store that Kraken cannot satisfy from `t.dmem` is a `nonmem_load`/`nonmem_store`
  effect. `Effects.All` maps those to `False` (`OmniSemantics.lean:80-81`). Since `R` ranges over
  every predicate, including `emp`, a proof cannot depend on memory outside the return slot and
  the reservation. §7 makes this syntactic for the integer profile.
- `#DE` (`divide_error`), `#GP` and `unimplemented` are also `False`, so a proof rules them out.
  This includes reaching a non-empty data directive (`X64/Semantics.lean:970-974`). A zero-length
  data directive is skipped like a label (`Semantics.lean:970-974`).
- Reaching the end of the program does not fail. `Directives.interp []` returns to the same PC
  (`Semantics.lean:980`), so execution stutters there. It cannot reach the postcondition, since
  `rsp` is still the entry value (only `ret` changes it, §7). And the subset rejects programs that
  can get there (§6.1: the last instruction is `ret`, and nothing jumps past it).
- **The boundary is the first return, for an external `ra`.** `CallSpec` identifies the final
  state only by `pc = ra`, and `Eventually` may also take further steps from a state with
  `pc = ra`. Showing that no state *before* the first `ret` satisfies the postcondition (its `rsp`
  is still the entry value, §7) is not enough on its own: if `ra` were an instruction address
  inside the routine, the model could continue there after the `ret`. The guarantee therefore uses
  only the instances of the theorem with an **external** `ra`, one outside `[S, S + size)`. A real
  return address is external: it follows a `call` in the caller's code, and the routine contains
  no `call` and is the whole of its section (§9.1). For an external `ra`, every PC reached before
  the first `ret` is an instruction address of the routine, so differs from `ra`. After the first
  `ret` the PC is `ra`. If `ra` is not an address of the program, it has no directives, and Kraken
  stutters there with the state unchanged (`Semantics.lean:980`). The one external address that
  *is* an address of the program is `S + size`, which carries the trailing labels (§6.1): there
  the directive list is those zero-size labels, which Kraken passes through to the empty list, so
  it stutters too. The stuttering lemma must cover both cases. So every path's final state is the state immediately after the first
  `ret`, and it satisfies the postcondition. Termination comes from `Implements` itself (`admits`
  alone allows an internal loop). The proof of this, from the §7 lemmas and the stuttering lemma
  (for addresses outside the program and for `S + size` with trailing labels), is an obligation of
  PR 1c.
- MXCSR and the x87 control word are not part of Kraken's `MachineData`
  (`X64/Semantics.lean:220-226`), so `Ret` says nothing about them. The integer profile preserves
  them syntactically (§6: no admitted instruction writes either), which is a CPU fact in the
  trusted base (§3.3, B8).

### 2.3 The shape of a proof is unchanged

Existing proofs move from `Implements.intro d h spec` to `Implements.intro (stack := d)` with the
same `spec` argument. The `∃ h` moves inside `ImplementsWith`, so that `ImplementsWith` no longer takes the
membership proof as an argument. `asm_vcgen` (milestone 3) reads `stack` from the goal.

### 2.4 `USize` [elaborated, proved]

`USize.toBitVec : BitVec System.Platform.numBits` is not definitionally 64 bits wide. We encode
`USize` through its zero extension:

```lean
instance instSysVScalarUSize : SysVScalar USize := ⟨64, fun u => u.toUInt64.toBitVec⟩
```

The kernel cannot reduce `numBits` (`getNumBits` is opaque and returns a subtype carrying
`numBits = 32 ∨ numBits = 64`, `Init/Prelude.lean:2434-2455`), so a proof about `USize` holds for
both widths. What a real call needs is that every 64-bit register pattern is the encoding of some
`USize`. Otherwise the argument premise `Holds a x` can be empty for a register with high bits set,
and the spec says nothing about that call. `toUInt64` is injective at both widths, but it is
onto only at 64 bits. Both facts are proved:

```lean
theorem usize_toUInt64_surj (h : System.Platform.numBits = 64) (x : UInt64) :
    ∃ u : USize, u.toUInt64 = x := by
  refine ⟨USize.ofNat x.toNat, ?_⟩
  apply UInt64.toNat_inj.mp
  rw [USize.toNat_toUInt64, USize.toNat_ofNat', h]
  exact Nat.mod_eq_of_lt x.toNat_lt

theorem usize_toUInt64_inj (u v : USize) (h : u.toUInt64 = v.toUInt64) : u = v := by
  apply USize.toNat_inj.mp
  have := congrArg UInt64.toNat h
  simpa [USize.toNat_toUInt64] using this
```

The premise `numBits = 64` is a fact about the runtime, not something the kernel knows. It is
part of B7 (§3.3) and of the supported configuration (§3.4): the build checks `sizeof(size_t) == 8`
in the C configuration probe, and the attribute refuses `USize` signatures when the elaborating
Lean reports `System.Platform.numBits ≠ 64`. Fixtures pass and return values with bit 63 set.

*As implemented (PR 1g).* The instance and both lemmas are in `AsmExtern/Spec.lean`. The
manifest's scalar types (`AsmExtern/Manifest.lean`) include `USize`: Lean type `USize`, C type
`size_t`, final type `USize`, and canonical instance `instSysVScalarUSize`. The canonical instance
builder (`Signature.fnInst`, shared by the attribute and the reader) passes that instance as the
`SysVScalar` argument of `instSysVFnArg` or `instSysVFnRet`. Its width is the literal `64`
(`SysVScalar.width USize = 64` holds by `rfl`), so the encoding in the certificate's type (§5.1)
and in the reader's rebuilt type does not mention `numBits` (the premise of milestone 9, below,
does). The attribute refuses a signature that contains `USize`
unless `System.Platform.numBits` is 64 in the elaborating process. The testing option
`asm_extern.testing.assume32Bit` simulates a 32-bit platform for the fixture, and can only make
the check stricter. The configuration check (§3.4) requires that the probe's `size_t` is 64 bits,
and that the runtime of the running Lake process reports `numBits = 64` (under the co-location
assumption of §3.4, that is the runtime images link). The toolchain's runtime's `lean_system_platform_nbits` returns the constant 64 [observed,
disassembled, `v4.37.0-rc2`].

A consequence of the encoding: a spec stated without a premise must hold at both widths. So such
a spec can be proved only if the function's result, zero-extended, does not depend on the width.
The bitwise operations, comparisons, `toUInt64` and constants qualify. Wrapping arithmetic whose
result depends on the width does not: for the encoded inputs `0xFFFFFFFF` and `1`, `x + y` is `0`
at 32 bits and `0x100000000` at 64 bits, so no routine implements it at both. Arithmetic that
cannot wrap at either width is not affected.

*As implemented (milestone 9), the premise.* The certificate of a signature with `USize` or
`ISize` (`Signature.hasPlatformWidth`) is

```lean
theorem foo._asm_verified : System.Platform.numBits = 64 → AsmExtern.Certified lit elit foo n
```

(`CertifiedFloat` for the float profile), with the premise `Manifest.platformPremise`, `64` as
`OfNat.ofNat` elaborates it. The type is still a function of the manifest and the classification
alone: the reader rebuilds it with the premise exactly when the signature has `USize` or `ISize`
and requires equality (§8.2), and replay requires each certificate to state `Certified` or
`CertifiedFloat`, under exactly this premise or none (`AsmExternTools/Replay.lean`). A spec may state
`System.Platform.numBits = 64 → Implements …` (or `ImplementsFloat`); a spec without it is
accepted as before, and its certificate does not use the hypothesis. The attribute refuses the
premise on a signature without `USize` or `ISize`, and any other premise is not recognized (the
spec does not state `Implements`). `asm_vcgen` introduces the premise as `h_bits` and keeps it in
the functional goals. Under it, `usize_toUInt64_add`, `usize_toUInt64_sub` and
`usize_toUInt64_mul` (`AsmExtern/Spec.lean`) give `(x + y).toUInt64 = x.toUInt64 + y.toUInt64`
and the same for `-` and `*`, so `leaq (%rdi,%rsi), %rax` implements `USize` addition.

The kernel never assumes the premise: a certificate under it says nothing about a 32-bit runtime.
For an image-checked build, the configuration check (§3.4) has established that the runtime the
image links reports `numBits = 64` and that `size_t` is 64 bits, so the premise holds for the
calls the guarantee of §1 is about, and the certificate's conclusion applies to them. The premise
adds no row to the trusted base: B7 and the co-location assumption of §3.4 already contain it.

The fixtures (`tests/AsmExternTests/USizeRoutines.lean`) prove `x ^^^ y`, `x.toUInt64` and a
constant without the premise, and `x + y` and `x * y` under it; `asm_extern_demo` calls the latter
with carries out of bit 31 and out of bit 63. `tests/AsmExternTests/Manifest.lean` checks that
the certificates of `usizeXor` and `usizeAdd` are under the premise and that of `umax` is not, and
`tests/AsmExternTests/Errors.lean` the refusals. In `tests/reader-fixture`, `USizeNoPremise`
builds a `USize` certificate without the premise (the testing option
`asm_extern.testing.dropPremise`), which the reader rejects.

---

## 3. Non-vacuity, and the bridge to a real call

### 3.1 The satisfiability lemma [elaborated, proved]

```lean
/-- A concrete entry state: `rsp = 0x10008`, the return address at `rsp`, `d` zero bytes below. -/
def entryState (d : Nat) (ra : Int64) : MachineData :=
  { regs := { rsp := 0x10008 }, df := false,
    dmem := (List.replicate d (0 : UInt8) ++ Int.toBytes 8 ra.toBitVec.toInt).At
      ((0x10008 : BitVec 64) - .ofNat 64 d) }

/-- For every budget `d ≤ 128` and return address, some machine state satisfies
`SysV.Call d emp ra`. -/
theorem call_satisfiable (d : Nat) (hd : d ≤ maxStack) (ra : Int64) :
    ∃ t : MachineData, SysV.Call d emp ra t := by
  refine ⟨entryState d ra, ?_, rfl, ?_⟩
  · simp [entryState, EntryAligned]
  · simp only [entryState, sep_emp]
    rw [sep_comm]
    have hlen : (List.replicate d (0 : UInt8)).length + (Int.toBytes 8 ra.toBitVec.toInt).length
        ≤ 2 ^ 64 := by
      simp [Int.toBytes_length]; unfold maxStack at hd; omega
    have h := Mem.At_append_sep _ _ ((0x10008 : BitVec 64) - .ofNat 64 d) hlen
    have h2 : (Eq ((List.replicate d (0 : UInt8) ++ Int.toBytes 8 ra.toBitVec.toInt).At
        ((0x10008 : BitVec 64) - .ofNat 64 d))) ((List.replicate d (0 : UInt8) ++
        Int.toBytes 8 ra.toBitVec.toInt).At ((0x10008 : BitVec 64) - .ofNat 64 d)) := rfl
    rw [h] at h2
    simp only [List.length_replicate, BitVec.sub_add_cancel] at h2
    exact Owned.intro h2 (by simp)
```

Proof sketch. Put the `d` reservation bytes and the eight return-address bytes in one list,
`zeros ++ bytes(ra)`, starting at `rsp − d`. `Mem.At_append_sep` (Kraken `SeparationMem.lean:112`)
splits that map into two disjoint maps, at `rsp − d` and `rsp − d + d = rsp`. The first is
`Owned d (rsp − d) = Reserve d rsp`, the second is `RetCell ra rsp`. Then commute, and drop
`⋆ emp`. The bound `d ≤ 128` is used only to keep the list shorter than `2^64`. In fact the
lemma holds for every `d ≤ 2^64 − 8`, and that is exactly why the bound must be part of the
statement: for larger `d`, `Call` is unsatisfiable.

`entryState` fixes `rsp` and leaves every other register at its default. So this lemma shows that
the precondition is satisfiable, not that it covers every real call. The frame version keeps
everything the caller supplies: arbitrary registers (so arbitrary arguments) and the *exact*
supplied frame, as the singleton predicate `Eq m`. Any `R` with `R m` then follows by
monotonicity of `⋆`. Milestone 1 proves it [statement]:

```lean
theorem call_satisfiable_frame (d : Nat) (hd : d ≤ maxStack) (ra : Int64)
    (regs : Reg64s) (m : Mem 64)
    (halign : regs.rsp.toNat % 16 = 8) (hlo : d ≤ regs.rsp.toNat)
    (hhi : regs.rsp.toNat + 8 ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, a ∈ m →
      a.toNat < regs.rsp.toNat - d ∨ regs.rsp.toNat + 8 ≤ a.toNat) :
    ∃ t : MachineData, t.regs = regs ∧ SysV.Call d (Eq m) ra t
```

### 3.2 Model non-vacuity [elaborated, proved]

Together with the layout that the attribute constructs (§4), `Implements` is a statement about at
least one execution *of the model*. That is what this theorem shows, and all it shows. That a
real call is one of the modelled executions is §3.3.

```lean
theorem Implements.exists_run {α : Type} [SysVFn α] {prog : Program} {entry : Kraken.Label}
    {f : α} {d : Nat} (h : Implements prog entry f d) (L : WellFormedLayout prog) (ra : Int64) :
    ∃ (hm : entry ∈ Kraken.Program.labels prog) (t : MachineData), SysV.Call d emp ra t ∧
      Eventually (step1 prog.toExecutable)
        (fun st => st.pc = ra ∧ SysV.Ret d emp ra t st.data ∧
          SysVFn.Spec f (argRegs t) st.data.regs.rax)
        ⟨t, (prog.toExecutable.labels.label? entry).get (Kraken.label?_isSome_of_mem hm)⟩ := by
  obtain ⟨hd, hm, hspec⟩ := h
  obtain ⟨t, ht⟩ := call_satisfiable d hd ra
  exact ⟨hm, t, ht, hspec emp ra t ht⟩
```

For example, `Implements` cannot hold for `loop: jmp loop; ret`. A fixture checks that every
accepted declaration's certificate yields `Implements.exists_run` (§5.1, `Certified.layout`).

### 3.3 The bridge: what we trust about a real call

`Implements` speaks about every state satisfying `SysV.Call`. That a call from Lean-compiled code
in the supported configuration (§3.4) produces such a state, and that the caller is satisfied by
`SysV.Ret`, is the trusted-base row "A real call meets `SysV.Call`". These are the facts it
consists of. The manual lists them with the same numbers.

| # | Fact | Source |
|---|---|---|
| B1 | On entry, `(rsp + 8) % 16 = 0` | psABI §3.2.2. Lean's C is compiled by a psABI-conforming C compiler, and the runtime's thread stacks are aligned |
| B2 | On entry, the 8 bytes at `rsp` hold a return address `ra`. Transferring control to `ra` with `rsp + 8`, and with the registers of B8 preserved, resumes the logical caller's continuation. This holds for a `call` and for a tail call (`jmp S`), where the slot holds the tail-calling function's own return address. `ra` lies outside the routine's section `[S, S + size)` (§2.2) | psABI §3.2. The C compiler may emit either form for a call to an `extern` function (`EmitC.lean:640-663`); the review observed a tail `jmp`. A return address follows a `call` in the caller's code, and the routine contains no `call` (§6.2) and is the whole of its section (§9.1) |
| B3 | On entry, DF is clear, and the caller expects it clear on return | psABI §3.2.1, *Registers* ("The direction flag DF … must be clear … on function entry and return") |
| B4a | *(ABI)* The 128 bytes `[rsp − 128, rsp)` are not modified by signal handlers or other asynchronous code of the same thread, and the caller keeps no live data below its own `rsp` across the call | psABI §3.2.2, red zone. A caller's red zone is dead at a call, since the callee may clobber it |
| B4b | *(environment)* Those 128 bytes are mapped and writable, and no other thread reads or writes them while the routine runs | the runtime's stacks (main thread and Lean task threads), and the absence of cross-thread stack sharing |
| B5 | The 8-byte return slot is mapped and readable (the caller just wrote it), and no other agent changes those eight bytes until the routine's `ret` reads them | B2; B10 for the routine's own thread; the absence of cross-thread stack writes (as B4b) |
| B6 | The routine's code is mapped executable and is not modified during the call | the loader, W^X, §9.3's `PF_X`/no-`PF_W` segment check |
| B7 | The argument registers hold the Lean C representation of each argument in their low bits (`uint8_t` for `Bool`/`UInt8`, …, `size_t` for `USize`; for the types of §10.1, the representation given there). Nothing is assumed about the upper bits. For `USize` and `ISize`, `size_t` is 64 bits (`numBits = 64`, §2.4) | Lean's C ABI (`EmitC.lean:490-512`) and the psABI scalar classification. Clang's unwritten extension of narrow arguments to 32 bits is *not* assumed |
| B8 | The caller expects `rbx, rbp, r12–r15`, `rsp`, DF, the MXCSR control bits and the x87 control word preserved, and nothing else. The integer profile contains no instruction that writes MXCSR or the x87 control word | psABI §3.2.1, *Register usage* figure. CPU documentation for the admitted instructions (§6) |
| B9 | A result is read from the low bits of `rax` that its C type covers (8 bits for `uint8_t`, …) | psABI. For `Bool`, Lean's C reads a `uint8_t` that is 0 or 1, which is `Holds` for `Bool`; for the types of §10.1, the representation given there |
| B10 | Execution is single-threaded with respect to the routine's own state: no other agent changes its registers. Signal handlers restore every register and flag they change | the kernel's signal delivery and `sigreturn` |
| B11 | No unwinding: no exception, `longjmp` or asynchronous cancellation unwinds through the routine. It has no unwind tables (§9.1) | PLAN.md's no-unwinding assumption. Lean's C code does not use C++ exceptions or `longjmp` across externs |
| B12 | The caller was compiled by Lean's C backend and a C compiler targeting x86-64 Linux LP64 SysV, in the configuration of §3.4 | §3.4, checked by the build |
| B13 | If a shadow stack is active, its top entry on entry equals `ra` | the CET shadow-stack semantics of the transfer that entered `S` (a `call` pushes both; a tail `jmp` leaves the caller's entry, which matches the slot) |
| B16 | *(milestone 8a, `float-v1` only)* For a signature with `k` stack words (`docs/stack.md` §1), the eightbytes `[rsp + 8, rsp + 8 + 8k)` hold, in argument order, the arguments for which no register of their class is left, each in the low bits of its eightbyte as in B7; they are mapped and readable, and no other agent changes them during the call | psABI §3.2.3, parameter passing, for the scalar C types of §10; checked from C and from compiled Lean by the fixtures of `docs/stack.md` §8 |

What the row does *not* need: anything about memory outside the return slot, the reservation and
(for `float-v1` with stack arguments, B16) the stack arguments (the integer profile never touches
memory, §7), or anything about the caller's frame. Since milestone 8a a `float-v1` routine stores
into its reservation and reloads what it stored, so B4a and B4b are relied on for the contents of
the reservation, not only for its being writable (`docs/stack.md` §5).

### 3.4 The supported configuration

Milestone 1 supports exactly one configuration. The facet checks it, for the defining module's
package and, in the image check, for every package that contributes an object to the image:
- **Backend.** The module's `backend` resolves to the C backend (`.default` or `.c`). Lake's
  `oFacet` builds LLVM bitcode for `.llvm` (`Build/Module.lean:1550-1555`), which emits no C
  prototype for §10 to check. `.llvm` is rejected.
- **Target.** The C compiler that builds the module's C (`leanc`, or the compiler named by
  `LEAN_CC`) reports `x86_64-*-linux-gnu` from `-dumpmachine`, and a configuration probe compiled
  with the module's flags `static_assert`s `sizeof(void*) == 8`, `sizeof(size_t) == 8` and
  `__x86_64__ && __linux__ && !_WIN32`. `System.Platform.target` describes the Lean installation,
  not the C compiler, and is not used for this.
- **Compiler flags, by exact allowlist.** No flag parser: each list must match exactly.
  - `leancArgs` is Lake's own default for the build type (`Config/LeanConfig.lean:117-121`, for
    example `-O3 -DNDEBUG` for `release`), plus Lake's `-DLEAN_EXPORTING` on export objects.
  - Every element of `moreLeancArgs` is one of `-O0`, `-O1`, `-O2`, `-O3`, `-Os`, `-g`, `-g0`,
    `-fomit-frame-pointer`, `-fno-omit-frame-pointer`. In particular no user `-D`/`-U` (a macro can
    rename the symbol after §10's prototype check), no `-W` or `-Wl,…` (linker forwarding such as
    `--wrap` can redirect references), no `-include`, no `-I`.
  - `weakLeancArgs` is empty.
  - `moreLinkArgs` and `weakLinkArgs` are empty, for every package that contributes an object to
    the image.
  - `LEAN_CC` is unset, so the C compiler is the toolchain's `leanc`.

  Anything else is an error naming the option and the package. Calling-convention options
  (`-mabi=ms`, `-m32`, `-mregparm`, `-ffixed-*`, …) are rejected along with everything else.
- **The environment.** *As implemented (PR 1e):* none of `LEAN_CC`, `CCC_OVERRIDE_OPTIONS`
  (clang applies it to every invocation, and an extra `-D` passes the target and probe checks),
  `CPATH`, `C_INCLUDE_PATH`, `CPLUS_INCLUDE_PATH`, `OBJC_INCLUDE_PATH`, `OBJCPLUS_INCLUDE_PATH`,
  `COMPILER_PATH`, `GCC_EXEC_PREFIX`, `LIBRARY_PATH` and `LEAN_AR` may be set; the error lists
  those that are, and the whole list. PR 1g adds `LAKE_OVERRIDE_LEAN` (the co-location assumption
  below).
- **The include path.** *As implemented (PR 1e):* the module's package must not set
  `bootstrap := true`. Lake compiles a bootstrap package's C with `-I` naming the headers in the
  package's own build directory (`Build/Module.lean:1484-1488`, `Build/Common.lean:889`) rather
  than the toolchain's, which the probe uses. No other Lake option changes that include path: the
  toolchain's include directory comes from the Lean installation, `-I` is not in the
  `moreLeancArgs` allowlist, and `weakLeancArgs` must be empty.
- **The tools.** *As implemented:* `as` and `ld` on `PATH` must report GNU `as` and GNU `ld`, and
  `llvm-objdump` and `llvm-readobj` LLVM 15. Their paths and versions are part of the
  configuration recorded in the inventory and the object job's trace.
- **Link flags at every level.** Lake also takes link arguments on each `lean_lib` and
  `lean_exe` (`moreLinkArgs`, `weakLinkArgs`), besides the package's. For every library and
  executable that contributes to the image, all of them are empty. (No link option is
  allowlisted in milestone 1.)
- **The checked link invocation (PR 1f).** Lake traces `moreLeancArgs` for a module's C object but
  passes `weakLeancArgs` untraced (`Build/Common.lean:874-885`), and an artifact cache can restore
  objects built elsewhere. So the current options alone say nothing about the objects actually
  linked. Image-checked status is therefore bound to one checked link invocation:
  `lake run asm_extern_imagecheck` performs the link itself, with Lake's link command and the
  checked (empty) flag lists, records the exact command line, and records the hash of every input
  it consumed: each caller C object, each facet `ld -r` aggregate, and every archive. For each
  caller C object, it compiles the module's C file again with `leanc` and the checked arguments,
  and requires the result to be byte-identical to the object that was linked. (This relies on `leanc` being deterministic for the same input and arguments; if it is not, the check fails closed.) For each aggregate,
  it requires the hash recorded by the facet (§8.3). An object restored from a cache, or built
  under different options, is caught by these hashes; nothing is deleted. The facet also adds the
  effective compiler arguments, with `-dumpmachine`, to its own trace.

*As implemented (PR 1g), the co-location assumption.* The `numBits` check below measures the
runtime of the running Lake process. The checked link takes the runtime libraries from the
selected Lean installation (`lean.leanLibDir`). The two are the same runtime when Lake is
co-located with that installation, which is how a toolchain ships Lake and how Lake selects the
installation by default. `LAKE_OVERRIDE_LEAN` makes Lake select another installation, so it is
in the list of rejected environment variables (fixture `LakeOverrideLean`). A Lake binary
outside any toolchain, which Lake also supports, is outside the supported configuration and is
not detected.

*As implemented (PR 1g), the `size_t` probe.* The probe includes `<stddef.h>`, the header from
which `lean/lean.h` takes `size_t`, and `static_assert`s `sizeof(size_t) * CHAR_BIT == 64` on
that `size_t`, not on the compiler's `__SIZE_TYPE__` macro. It then includes `lean/lean.h`, so
the toolchain's header must also compile under the library's flags. A `size_t` narrower than the
pointers fails at that assertion. There are two fixtures. `ProbeSizeT` passes
`-D__SIZE_TYPE__=unsigned int`, which keeps 64-bit pointers. `ProbeTypedef` puts a `<stddef.h>`
first on the include path that declares a 32-bit `size_t` while leaving `__SIZE_TYPE__` at 64 bits,
so an assertion on the macro would pass it. Right after the probe, the check requires `System.Platform.numBits = 64` as the
toolchain's runtime reports it (Lake runs on the runtime that images link, §2.4). The value goes
into the configuration record. The fixture sets `ASM_EXTERN_TESTING_ASSUME_32BIT`, a testing
variable that can only make the check fail.

*As implemented (PR 1e).* The check runs in the `asm_extern.read` library facet on every build,
after the library's modules are elaborated and before the reader runs; nothing is assembled before
it passes. Its order is: the backend; the target (`-dumpmachine` of the C compiler Lake would use,
`LEAN_CC` included); the probe, with the library's `leancArgs` and `weakLeancArgs`; the
environment; the toolchain's own compiler (`customCc` false); `bootstrap` unset; the allowlists, for the package, the
library, then the package, every other library and every executable of the package, then the
same for the root package if it is another one (each with its `moreLeancArgs`, `weakLeancArgs`,
`moreLinkArgs` and `weakLinkArgs`: a sibling library's `-D` can rename the routine in its own
callers); the tools. The target and probe come first so that each has a
fixture of its own (a cross-compiler through `LEAN_CC`; `-m32`). The other packages of the
workspace are the image check's. The toolchain's C compiler rejects `-mabi=ms` for this target
outright, so the `weakLeancArgs` fixture uses a harmless option instead.

*As implemented (PR 1f), workspace-wide configuration and the checked link.* `lake run
asm_extern_imagecheck TARGET` runs the configuration check above for the library of every module
linked into the target, so every package that contributes a Lean object is checked (the target
executable's own link options are its package's, checked with it). It then performs the link of
`LeanExe.recBuildExe` (or `LeanLib.recBuildShared` for `LIB:shared`) itself: the same objects,
libraries and link arguments, with `leanc` (the toolchain's `clang`, which links with the
toolchain's LLD, not GNU `ld`), plus `-Wl,-Map=…`, `-Wl,--trace`, `-Wl,--print-gc-sections` and
`-Wl,-y,S` for every routine. It records the command and the SHA-256 of every input file the
linker's trace lists, archives included. Every linked object must be a native facet result,
fetched by the same job, of a module linked into the target: a facet aggregate (whose SHA-256 must
be the one its member record lists) or a Lean module's C object. Any other input (`moreLinkObjs`,
another native facet, a path the job did not return) and any library (extern libraries,
`moreLinkLibs`) is rejected (§9.3), so nothing is linked that the configuration check and the
recompilation do not cover. The configuration check is run once per library, identified by its
package's directory and its name (two packages may each have a library of the same name). Every
Lean module's C object is recompiled from the C file of its build result (whose hash
is checked against Lake's), with the arguments of `Lake.Internal.buildLeanO`, and must be
byte-identical to the object linked; recompilation was observed to be deterministic, independent
of the output path. Since `weakLeancArgs` is untraced, `lake build` does not rebuild an object
built under another value; the error says to remove the object and build again, and the
incompatible→clean fixture does exactly that (§13). The checked image is written to
`.lake/build/asm_extern/image/<kind>/<package>/<name>/elf/`, not to Lake's `bin` or `lib`
directory; its records are in the directory above, so that no target file name (an `exeName` of
`image.json` or `replay.json`) can collide with them.

In the review, the same four-argument C prototype compiled with GCC under SysV and under
`-mabi=ms` put its first argument in `edi` and `ecx` respectively, so this is not hypothetical. The cross-target fixture
changes the real build configuration (§13).

---

## 4. Constructing the layout

`Implements` quantifies over `[WellFormedLayout prog]`. Kraken's `WellFormedLayout`
(`Layout.lean:104-106`) has two fields beyond `Layout`: `no_overflow : p.size < 2^64` and
`unique_labels : p.labels.Nodup`. If either fails for every layout, the quantifier is empty and the
statement is vacuous. A program with a duplicated label makes this concrete [elaborated]:

```lean
def dup : Program := [.label "a", .label "a", .instr (.regular .W64 .W64 .ret)]
example : WellFormedLayout dup → False := fun l => by
  have := l.unique_labels; revert this; decide
```

so `Implements dup "a" f` holds for every `f`, with `fun [L] => absurd L.unique_labels (by decide)`
as the third component.

**Construction.** The attribute builds, in the kernel, a layout for the *frozen literal* `lit`
(§5). Its start and instruction sizes are irrelevant to non-vacuity: `Implements` quantifies over
all of them. So we take the simplest layout [elaborated]:

```lean
@[reducible] def unitLayout (p : Program) : Layout p where
  start := 0
  instrSize _ := 1
  instrSize_pos _ := Nat.one_pos

def Directive.isData : Directive → Bool
  | .byteArray _ | .word _ _ => true
  | _ => false

/-- Proved once. Without data directives, the unit layout's size is at most the length. -/
theorem size_unitLayout_le (p : Program) (h : ∀ d ∈ p, Directive.isData d = false) :
    Kraken.Program.size p (layout := unitLayout p) ≤ p.length

@[instance_reducible] def mkLayout (p : Program)
    (hdata : (p.all fun d => !Directive.isData d) = true) (hlen : p.length < 2^64)
    (hlabels : (Kraken.Program.labels p).Nodup) : WellFormedLayout p :=
  { unitLayout p with
    no_overflow := Nat.lt_of_le_of_lt (size_unitLayout_le p (by simpa using hdata)) hlen
    unique_labels := hlabels }
```

The attribute adds

```lean
noncomputable def foo._asm_layout : WellFormedLayout lit :=
  mkLayout lit (of_decide_eq_true (Eq.refl true)) (of_decide_eq_true (Eq.refl true))
    (of_decide_eq_true (Eq.refl true))
```

with the kernel evaluating the three `decide`s. No elaborator `whnf`, and no `Lean.ofReduceBool`.
The certificate records `Nonempty (WellFormedLayout lit)` from it (§5.1).

Two measured details:
- Deciding `Program.size p < 2^64` directly is quadratic. `Program.size` sums `Layout.size i`,
  and each `Layout.size i` indexes the list with `p[i]?`. On 502 directives it took 16 s in the
  kernel. With `size_unitLayout_le`, the three checks together take 58 ms.
- Milestone 5 adds constants (`byteArray` after the code). `size_unitLayout_le` then becomes
  `size ≤ length + data bytes`, and the program-length bound becomes a bound on that sum.

**The physical layout.** The real placement must be one of the layouts the theorem quantifies
over. The object check (§9.2) instantiates Kraken's `Layout` with the section's start and the
**decoded byte length** of each instruction, checks `WellFormedLayout`'s two conditions for it,
and computes every label address with Kraken's own `Executable` label map for that layout. So the
branch targets it compares are the ones the theorem's semantics uses for the real placement.

**Closedness.** Separately, every label the program refers to must be defined in it:

```lean
def Closed (p : Program) : Prop := ∀ l ∈ p.usedLabels, l ∈ Kraken.Program.labels p
```

(`Kraken/X64/LabelSet.lean:77`). This is part of the subset check (§6), not of the layout.
Kraken resolves an undefined label to the opaque `unresolvedLabel l` (`Layout.lean:28`), while
GNU `as` resolves it to an external symbol that the linker binds to whatever has that name. A
proof cannot reason about `unresolvedLabel`, so such a jump is unprovable when it is reached, but
it could sit in dead code. The emitted object must still contain no reference to anything
outside the routine (§9.2: no relocations at all).

**Why this rules out the vacuity.** The attribute's checks run on the literal that the spec is
transported to (§5). If `lit` has a duplicate label or more than `2^64` bytes, `foo._asm_layout`
cannot be built and the attribute fails with "the program has no well-formed layout". If it is
built, it is a witness for the instance quantifier, so with §3.2 the spec is about an execution.

---

## 5. The freeze and the certificate

### 5.1 Pipeline

Given `spec : Implements prog entry f d`, after the type checks of §12:

1. **Early check (friendly, not trusted).** Find any constant reachable from `prog` and `entry`
   outside `Init`, `Std`, `Lean` and `Kraken` that has `@[implemented_by]`, `@[extern]` or is
   `opaque`/`partial`. Report it. This is today's `findOverride?` (`Attr.lean:71-81`), extended
   to `opaque` and `partial`. Also report the first constant whose body is not available for
   unfolding (§5.3).
2. **Evaluate once.** `v ← evalExpr Program prog` and `e ← evalExpr String entry`. This compiles
   and runs code in the elaborating process (`Meta/Eval.lean:39`). If the result is a wrong but
   well-formed value, step 4 fails. The argument assumes that the evaluated code does not corrupt
   the elaborating process itself. That assumption is a trusted-base row (§14), and replay (§5.5)
   is what removes its consequences. A noncomputable `prog` is an error ("must be computable").
3. **Reify.** `lit := reifyProgram v` and `elit := mkStrLit e`, following the grammar of §5.2.
   Check the resource budget (§5.4).
4. **Kernel equality.** Add

   ```lean
   theorem foo._asm_frozen : prog = lit ∧ entry = elit := ⟨Eq.refl lit, Eq.refl elit⟩
   ```

   The kernel accepts it only if `prog` and `lit` are definitionally equal, by unfolding `prog`.
   No `Decidable` instance and no native reduction are involved, so `#print axioms` is empty
   [elaborated, for the `prog = lit` half].
5. **Subset and layout.** Add `foo._asm_subset : IntProfile.admits lit elit = true := Eq.refl true`
   and `foo._asm_layout` (§4).
6. **The certificate.** Add *the* declaration that the build stands on, one per routine:

   ```lean
   /-- [elaborated] Everything the build relies on, about the literal. -/
   structure Certified {α : Type} [SysVFn α] (lit : Program) (entry : Kraken.Label) (f : α)
       (stack : Nat) : Prop where
     implements : Implements lit entry f stack
     subset : IntProfile.admits lit entry = true
     layout : Nonempty (WellFormedLayout lit)

   theorem foo._asm_verified : AsmExtern.Certified lit elit foo n :=
     ⟨foo._asm_frozen.1 ▸ foo._asm_frozen.2 ▸ spec, foo._asm_subset, ⟨foo._asm_layout⟩⟩
     -- sketch; the kernel also checks `f ≡ foo` and that the spec's stack argument ≡ `n`
   ```

   Its type mentions only `Certified`, the canonical `SysVFn` instance for `foo`'s type, the
   literal, the entry string literal, the constant `foo` and the raw numeral `n`; for a
   signature with `USize` or `ISize`, it is under the premise `System.Platform.numBits = 64`
   (§2.4). The build reads
   this type, not the manifest's copy of it (§8.3), and the object check's input is the literal
   decoded from this type (§9.2).
7. **Decode the literal, not the value.** `w ← unreifyProgram lit`, a pattern match over the
   grammar that fails on anything outside it. Then a sanity check `w == v` (`DecidableEq Program`).
   The emitter and the manifest use `w`.
8. **Record.** Emit the source from `w` (§9.1), build the manifest (§8), set
   `@[extern "asm_extern_<mangled foo>"]`.

**Kernel checking is forced.** Every declaration in steps 4–6 is added with `Elab.async := false`
and `debug.skipKernelTC := false`, and the attribute fails if `debug.skipKernelTC` is set in the
options in scope at the declaration. Asynchronous checking would let a failed check surface after
the manifest was recorded (`addDecl` defers to a task, `AddDecl.lean:186-191`, and `Elab.async`
defaults to `true` on the command line, `CoreM.lean:35-41`). That covers the declarations the
attribute generates. It does not cover `spec`, or anything `spec` depends on, which may have been
added earlier with checking skipped. In the scratch project, a `theorem bad : (1 : Nat) = 2` added
through `addDecl` under `debug.skipKernelTC` was accepted, and `theorem uses_bad := bad` reported
"does not depend on any axioms". Axiom collection walks names and trusts imported summaries
(`Util/CollectAxioms.lean:37`), so it cannot detect this. Replay (§5.5) does.

A compiler override anywhere in `prog`'s dependencies can at worst make step 4 (or step 1) fail.
It cannot change `w`, which is the only input to emission, or the certificate's type, which is the
object check's input.

### 5.2 The reification grammar

`lit` is a closed term generated by this grammar, with **every** argument explicit, including
the type parameters and indices of the inductive families, and universe level `0` on `List`:

```
P     ::= @List.nil  D                      D := Kraken.Directive Instr ConstExpr
        | @List.cons D Dir P
Dir   ::= @Kraken.Directive.label     Instr ConstExpr S
        | @Kraken.Directive.instr     Instr ConstExpr I
        | @Kraken.Directive.byteArray Instr ConstExpr BA       -- grammar only: not in the integer profile
        | @Kraken.Directive.word      Instr ConstExpr N CE     -- grammar only: not in the integer profile
I     ::= Instr.regular W W Op | Instr.avx W AW AOp
Op    ::= @Operation.<c> W a₁ … aₖ           -- each constructor of Kraken/X64/Syntax.lean:184-257,
                                             -- with implicit widths (movsx/movzx `w'`) explicit
CE    ::= ConstExpr.label S | ConstExpr.int64 I64
        | ConstExpr.before_current_instruction | ConstExpr.after_current_instruction
        | ConstExpr.add CE CE | ConstExpr.sub CE CE
W     ::= Width.W8 | Width.W16 | Width.W32 | Width.W64          (likewise AvxWidth, Reg64, RegMm,
                                                                 CondCode, PrefetchLevel)
R     ::= @Reg.low Reg64 W | Reg.ah | Reg.bh | Reg.ch | Reg.dh   (and every other family:
        RegOrMem, Operand, AddrExpr.mk, AddrIndex.mk, RegOrRip, ShiftCountExpr, RelRegOrMem)
Opt T ::= @Option.none T | @Option.some T x
B     ::= Bool.true | Bool.false
I64   ::= Int64.ofUInt64 (UInt64.ofBitVec (BitVec.ofNat 64 n))      0 ≤ n < 2^64, n a raw literal
U8    ::= UInt8.ofBitVec (BitVec.ofNat 8 n)                         0 ≤ n < 256
BA    ::= ByteArray.mk (@Array.mk UInt8 L)     L a List.cons/List.nil chain of U8
N     ::= raw natural literal (Expr.lit (.natVal n))
S     ::= raw string literal  (Expr.lit (.strVal s))
```

The only non-constructor constant in the grammar is `BitVec.ofNat`. `Int64.ofUInt64`,
`UInt64.ofBitVec`, `UInt8.ofBitVec`, `ByteArray.mk` and `Array.mk` are structure constructors in
`v4.37.0-rc2`.

**Why not `ToExpr`.** Kraken derives `Lean.ToExpr` for every syntax type (`Syntax.lean:10-305`),
and the derived instances call Lean's `ToExpr Int64` (`Lean/ToExpr.lean:159-170`). That instance
produces `@OfNat.ofNat Int64 n (Int64.instOfNat n)` for non-negative values and
`@Neg.neg Int64 Int64.instNeg (OfNat.ofNat …)` for negative ones. `ToExpr UInt64` uses `OfNat`
too (`ToExpr.lean:106-111`). These are correct, but they give two shapes per type, depend on
instance constants, and make `unreifyProgram` match on instance terms. `BitVec.ofNat 64 n` with
`n` in range has one shape per value, which makes the grammar and the decoder one-to-one. Lean's
own `ToExpr (BitVec n)` (`ToExpr.lean:80-83`) uses the same form. Kraken's derived `ToExpr` is not
used anywhere in the freeze. Elaborated output of the prototype freeze for `addq $-5, %rax`:

```
ConstExpr.int64 (Int64.ofUInt64 (UInt64.ofBitVec (BitVec.ofNat (nat_lit 64) (nat_lit 18446744073709551611))))
```

Strings are raw literals. The kernel compares string literals natively, and no
`String.ofByteArray … isValidUTF8` proof term appears.

`reifyProgram` and `unreifyProgram` live in `Freeze.lean`. They are written by hand, one clause
per constructor, generated mechanically from `Syntax.lean` and checked by a test that runs
`unreify ∘ reify = id` on Kraken's fuzzer programs and on every test program. When Kraken adds
a constructor, both functions fail to compile until it is handled (no wildcard clauses). The
manifest reader (§8.2) uses the same `unreifyProgram` on the certificate's type.

### 5.3 What the kernel check rules out, and what it does not

- `@[implemented_by evil] def prog := good`. The value is `evil`'s, the kernel unfolds `good`,
  and the check fails [elaborated: "(kernel) declaration type mismatch"].
- `opaque prog : Program := q`. The compiled code returns `q`, but the kernel cannot unfold
  `prog`, so the check fails even though the value is "right" [elaborated]. `partial def`
  compiles to an `opaque` with an `implemented_by`, and behaves the same.
- A program computed by structural recursion is accepted [elaborated: a 502-directive program
  built by `body : Nat → Program`].
- Well-founded recursion. rc2 compiles a recursion with a recognised natural-number measure
  through a reducible `WellFounded.Nat.fix` (`Elab/PreDefinition/WF/Fix.lean:315-322`), which the
  kernel unfolds. A general measure goes through `WellFounded.fix`, whose `Acc` proofs come from
  `Classical.choice`-based terms that do not reduce (`Init/WF.lean:121-124, 621-636`). Measured
  with the prototype freeze: a halving recursion with `termination_by n` froze (7 directives,
  2 ms). A different two-argument recursion with a lexicographic measure `(n, m)` failed the
  kernel equality with "declaration type mismatch", and so did, in the review, a pair-measure
  version of the same halving computation. Both outcomes are sound, and both are pinned as fixtures. The
  failure gets a hint ("use structural recursion or a `Nat` measure").
- Imported programs are supported. Under the module system, a definition from another module is
  unfoldable only if its body is exposed (`@[expose]`, or the importer uses `import all`). The
  check needs every *computational* dependency's body, not just `prog`'s: an exposed `prog` that
  calls a helper whose body is hidden still fails. The early check (§5.1, step 1) walks the
  dependencies and names the first constant whose body is unavailable: "asm_extern: the kernel
  cannot unfold `M.helper` (its body is not exposed to this module). Mark it `@[expose]`, or
  `import all M`."
- Not ruled out, and not needed: that `evalExpr` produced `v` honestly. `v` only matters through
  `lit`, and `lit` only matters after the kernel accepts `prog = lit`. This relies on the process
  integrity assumption of §5.1, step 2.

### 5.4 Resource budget

- At most 16384 directives in `v`, checked before reification.
- The kernel checks in steps 4–6 run with `maxHeartbeats := asm_extern.kernelHeartbeats`
  (default 200000, Lean's unit) and `maxRecDepth := 65536`. Exhausting it is an error:
  "asm_extern: the kernel could not check `prog = <literal>` within the budget
  (`asm_extern.kernelHeartbeats = N`)".
- Measured with the prototype freeze: `prog = lit` for 7 directives took 1 ms, for 502 directives
  25 ms. `IntProfile.admits` on 502 directives took 366–445 ms, the layout 58 ms.

### 5.5 Axiom audit and replay

- **Axiom audit.** The attribute requires `collectAxioms foo._asm_verified ⊆ {propext,
  Classical.choice, Quot.sound}`, on the final certificate, not just on `spec`. This catches
  `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` and the auxiliary axioms that rc2's
  `native_decide` creates (named `<decl>._native.native_decide.ax_1_1`, `Meta/Native.lean:73-87`).
- **What replay removes, and only that.** A contributing `.olean` may contain a declaration
  that was never kernel-checked (§5.1). Replay re-runs the kernel's checks on every declaration
  that a certificate depends on, outside the pinned modules. A declaration that skipped its check
  and is ill-typed is rejected. One that skipped its check but is well-typed passes, which is
  harmless: it is then exactly what a check would have accepted. That is its whole claim. It does not authenticate the
  *meaning* of the statement: a module that defines its own, well-typed `Certified` or `Implements`
  under the expected name would replay without complaint in an empty environment. So replay
  starts from the pinned trusted modules instead of from nothing.
- **Procedure.** `asm_extern_replay` is an executable of this package, run as one subprocess per
  module.
  1. It builds a *base environment* by importing only the pinned trusted modules: `Init`, `Std`
     and `Lean` from the toolchain, and `Kraken` and `AsmExtern` as built from the revisions in
     the package's `lake-manifest.json`.
  2. It imports the target module separately and collects the dependency closure of each
     certificate named in the inventory it is given (constants used by types and values, plus each
     inductive's constructors and recursors). *As implemented (PR 1f):* the module must be one the
     inventory's reader run audited; each certificate it lists must be a theorem defined in the
     module, with the type hash the inventory records; a theorem of the module named
     `…._asm_verified` that the inventory does not list is an error; and every `.olean` part of
     the target outside the toolchain must be one the inventory lists, with the same SHA-256.
  3. For each closure constant that is already in the base environment, it requires the stored
     declaration to be *identical* to the base one (a conflicting declaration under a pinned name
     is an error). Every other closure constant is replayed into the base environment with
     `Environment.replay`, the function rc2's `leanchecker` uses (`LeanChecker.lean:17-45`).
  4. On the resulting environment, it walks the closure itself (no precomputed summaries) and
     requires that the only axioms are `propext`, `Classical.choice` and `Quot.sound`, as declared
     in the base environment.
  5. It writes a replay record: the inventory and its SHA-256, the inventory's certificate names,
     the hash of each certificate's type, and the hashes of every `.olean` part it imported,
     transitively, including the pinned modules' and the toolchain's own. Replay-checked status
     (§1) belongs to an image only when the record's inventory is exactly that image's, and its
     `.olean` hashes exactly those of the build that produced the image's facet objects; the ELF's
     digest is then recorded with the records. *As implemented (PR 1f):* `lake run
     asm_extern_replay --image TARGET` reads the image record `image.json` that the image check
     wrote, requires the checked image and the image check's reader inventory (the reader run on
     every linked module) to still have the digests recorded there, requires the image's routines,
     retained and discarded, to be exactly the inventory's, replays every module with a routine
     against that inventory (so with its certificates and its `.olean` digests, step 2), and
     writes `replay.json`: the target, the ELF digest, the digests of the image record, the
     inventory and every per-module record, the toolchain, and the status `replay-checked`. The image record must
     be that target's (its kind, package and name, §9.3), not another's at a colliding path. The
     pinned `Kraken` is the package that `asm_extern`'s own dependency edge resolves to (Lake
     resolves a dependency to any workspace package of that name, so a root package named
     `Kraken` would otherwise be taken); it must not be the root package, and must be a git
     checkout of its own at the revision `asm_extern`'s `lake-manifest.json` pins, with no
     change to a tracked file. This is checked before anything is built (`tests/samekraken` for a
     root package named `Kraken`, `tests/krakenpin` for another revision and a changed file).
     *Artifacts.* Each module is imported from exactly the `.olean` files of the reader request
     beside the inventory (`--parts`), which are those of Lake's build results, not re-resolved
     through `LEAN_PATH`; the pinned modules come from the toolchain and the base directories.
     (Limitation: a pinned module that Lake restores from its artifact cache to a path other than
     its package's build directory is not the base's file, and the replay rejects it; no
     cache-backed fixture is run.) *The toolchain.* The image record holds the toolchain's commit
     and sysroot; the replay requires the workspace's toolchain to be that one, and every
     per-module record to have been written with it. The toolchain's own `.olean` parts are
     bound by this identity, not by per-file digests (the inventory lists the digests of the parts
     outside the toolchain only). *Publication.* The per-module records are written to staged
     files and published together, with a new `replay.json`, only when every module passes; a
     failed run leaves the earlier records and `replay.json` unchanged. Without `--image`, each module is
     replayed against the inventory of its library, produced afresh by the `asm_extern.read`
     facet.

  It runs in CI for every test module, and downstream as `lake run asm_extern_replay`.
- **Evidence so far.** [elaborated, as scratch scripts, one process per root: the closure of a
  frozen theorem had 556 constants and replayed into an *empty* environment in about 4 s, including
  the import; the review also replayed the 8,076-constant closure of `Implements.exists_run`. The
  closure of `uses_bad` above was rejected with "(kernel) declaration type mismatch, 'bad' has type
  Eq 1 1 but it is expected to have type Eq 1 2". A combined driver that imported two modules in
  one process stalled in the review's rerun. The scratch script replays into an empty environment,
  keeps no result, and does no axiom audit.] Obligations of PR 1b: the base-environment replay, the
  conflict check, the audit, the record, and a multi-module CI fixture run as separate processes.
- **Trust that remains.** The kernel, the provenance of the pinned modules' `.olean` files, and the
  reader that decodes the certificate (§14). Running an independent kernel (`lean4lean`, shipped
  with rc2) on the same closure is a possible later addition, not part of milestone 1.

### 5.6 Freeze fixtures

These are **unit tests of the freeze command** (`#asm_extern_freeze p`, a test-only command that
runs §5.1 steps 2–4 on `p` alone). They are separate from the attribute fixtures of §13, which go
through every check of §12, starting from a clean `Implements` proof.

| Fixture | Expected |
|---|---|
| literal `⸨prog| … ⸩` | accepted. `#check p._asm_frozen` (`#guard_msgs`) shows the canonical literal |
| computed by structural recursion | accepted, with the same literal as the equivalent written-out program |
| computed by well-founded recursion, `termination_by n` | accepted |
| computed by well-founded recursion, lexicographic measure | `asm_extern: the kernel rejected `p = <literal>` …` with the recursion hint |
| `opaque` program | `asm_extern: could not check that `p` equals its evaluated value: the kernel cannot unfold `p` (it is opaque). Define the program with `def`.` |
| `partial def` program | same message, "(it is `partial`)" |
| `@[implemented_by evil]` reachable from `p`, early check disabled (`asm_extern.testing.skipOverrideCheck`) | `asm_extern: the kernel rejected `p = <literal>`: compiled evaluation of the program disagrees with its definition` |
| `@[extern]` function in `p`'s computation, early check disabled | same kernel message |
| imported `p` whose helper's body is hidden | `asm_extern: the kernel cannot unfold `M.helper` …` |
| noncomputable `p` | `asm_extern: the program `p` is noncomputable; it must be evaluable` |
| more than 16384 directives | `asm_extern: the program has N directives; at most 16384 are supported` |

---

## 6. The subset (integer profile `int-v1`, ISA baseline x86-64-v1)

### 6.1 The check [elaborated]

The subset is a Boolean function in `AsmExtern`, and `foo._asm_subset : admits lit elit = true`
is checked by the kernel. The checker's *code* is therefore not trusted, only its *meaning* (§7
connects that meaning to Kraken's semantics). The attribute runs the same function first, in
compiled code, to report the first offending directive with its index and a reason.

```lean
namespace IntProfile

/-- A register operand that may be read: any low register (high-byte registers are rejected). -/
def rd {w} : Reg w → Bool
  | .low _ _ => true
  | _ => false

/-- A register operand that may be written: a low register other than `rsp`/`esp`/`sp`/`spl`. -/
def wr {w} : Reg w → Bool
  | .low .rsp _ => false
  | .low _ _ => true
  | _ => false

/-- Immediates are plain integers in the range the encoding (and GNU `as`) accepts for `w`. -/
def immFits (w : Width) (i : Int64) : Bool :=
  let v := i.toInt
  match w with
  | .W8 => -128 ≤ v && v < 256
  | .W16 => -32768 ≤ v && v < 65536
  | .W32 => -2147483648 ≤ v && v < 4294967296
  | .W64 => -2147483648 ≤ v && v < 2147483648   -- imm32, sign-extended

def imm (w : Width) : ConstExpr → Bool
  | .int64 i => immFits w i
  | _ => false

/-- `RegOrMem` operands must be registers: no memory operands at all. -/
def rmRd {w} : RegOrMem w → Bool | .reg r => rd r | .mem _ => false
def rmWr {w} : RegOrMem w → Bool | .reg r => wr r | .mem _ => false

def src {w} : Operand w → Bool
  | .regOrMem m => rmRd m
  | .imm c => imm w c

/-- The masked count (`count & 31`, or `& 63` at 64 bits) of an immediate must be non-zero. A
`%cl` count is allowed at every width (Q16, settled by the citations of §6.2). -/
def count (w : Width) : ShiftCountExpr → Bool
  | .cl => true
  | .imm8 (.int64 i) => 0 ≤ i.toInt && i.toInt < 256 &&
      (i.toInt.toNat &&& (if w == .W64 then 63 else 31)) != 0
  | .imm8 _ => false

/-- `lea` computes an address but does not access memory: register or absent base (no `%rip`),
index other than `rsp` (not encodable), integer displacement. -/
def leaAddr (a : AddrExpr) : Bool :=
  (match a.base with | none | some (.reg _) => true | some .rip => false) &&
  (match a.idx with | none => true | some ⟨r, _⟩ => r != .rsp) &&
  (match a.disp with | .int64 i => immFits .W64 i | _ => false)

def wide (w : Width) : Bool := w == .W16 || w == .W32 || w == .W64

def op {w} : Operation w → Bool
  -- `mov` to a register is the one instruction with a full 64-bit immediate (`movabs`)
  | .mov d (.imm (.int64 i)) => rmWr d && (w == .W64 || immFits w i)
  | .mov d s => rmWr d && src s
  | .movsx (w' := w') d s | .movzx (w' := w') d s =>
      rmWr d && rmRd s && (w' == .W8 && wide w || w' == .W16 && (w == .W32 || w == .W64))
  | .cmovcc _ d s => wr d && rmRd s && wide w
  | .setcc _ d => rmWr d && w == .W8
  | .lea d a => wr d && (w == .W32 || w == .W64) && leaAddr a
  | .add d s | .adc d s | .sub d s | .sbb d s => rmWr d && src s
  | .cmp a b | .test a b => rmRd a && src b
  | .inc d | .dec d | .neg d => rmWr d
  | .mul s | .imul1 s | .div s | .idiv s => rmRd s
  | .imul none a b => wide w && rmWr a && (match b with | .regOrMem m => rmRd m | .imm _ => false)
  | .imul (some d) a b => wide w && rmWr d && rmRd a && (match b with | .imm c => imm w c | _ => false)
  | .and d s | .or d s | .xor d s => rmWr d && src s
  | .not d => rmWr d
  | .shl d c | .shr d c | .sar d c | .rol d c | .ror d c | .rcl d c | .rcr d c => rmWr d && count w c
  | .shld d s c | .shrd d s c => wide w && rmWr d && rd s && count w c
  | .bswap d => wr d && (w == .W32 || w == .W64)
  -- operation width fixed at W64 for the forms whose width index Kraken ignores
  | .cld | .jcc _ _ | .jrcxz _ | .ret | .nop 1 => w == .W64
  | .jmp (.rel (.sub (.label _) .after_current_instruction)) => w == .W64
  | _ => false                                  -- includes `xchg` and `btc` (see the table)

def instr : Instr → Bool
  | .regular .W64 _ o => op o        -- 64-bit addressing only (no `addr32` prefix)
  | _ => false                       -- every `Instr.avx`

def directive : Directive → Bool
  | .label _ => true
  | .instr i => instr i
  | .byteArray _ | .word _ _ => false

def isLabel : Directive → Bool | .label _ => true | _ => false
def isRet : Directive → Bool | .instr (.regular .W64 .W64 .ret) => true | _ => false

/-- Labels after the last instruction (for example clang's `.Lfunc_end0`). -/
def trailingLabels (p : Program) : List Kraken.Label :=
  Kraken.Program.labels (p.reverse.takeWhile isLabel)

/-- Labels are printed into assembler source verbatim, so they must be plain identifiers:
`[A-Za-z_][A-Za-z0-9_]*`, or `.L[A-Za-z0-9_]+` (as clang emits). -/
def labelChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_'

def labelOk (l : Kraken.Label) : Bool :=
  match l.toList with
  | '.' :: 'L' :: c :: cs => (c :: cs).all labelChar
  | c :: cs => (labelChar c && !('0' ≤ c && c ≤ '9')) && cs.all labelChar
  | [] => false

def admits (p : Program) (entry : Kraken.Label) : Bool :=
  p.head? == some (.label entry) &&                              -- entry is the first directive
  ((p.reverse.dropWhile isLabel).head?.map isRet).getD false &&  -- the last instruction is `ret`
  (trailingLabels p).all (· ∉ p.usedLabels) &&                    -- nothing jumps past it
  p.all directive &&
  p.usedLabels.all (· ∈ Kraken.Program.labels p) &&               -- closed
  ((Kraken.Program.labels p).Nodup &&
    (Kraken.Program.labels p).all labelOk)                        -- printable as identifiers

end IntProfile
```

Elaborated fixtures (of the version before this revision's `count`, widthless-width and `xchg`
changes): the example program and clang-style output with a trailing `.Lfunc_end0:` are admitted.
A program that jumps to a label after its final `ret` is rejected, and so is a program whose first
directive is not the entry label.

**Widthless forms.** Kraken's parser gives `cld`, `nop`, `jmp`, `jcc` and `ret` the operation
width `W64` [observed], and Kraken's semantics ignores the index for them. The subset admits only
`W64`, so each has one representation, which the object check compares (§9.2).

### 6.2 Classification of every Kraken constructor

`Operation` (`Kraken/X64/Syntax.lean:184-257`). "reg" means register operands only (no
`RegOrMem.mem`), "imm" means `ConstExpr.int64` in the range of `immFits`, and "no rsp write"
applies to every written register.

**Citation requirement.** Each admitted row gets, in the implementation PR, a citation to the
Intel SDM and AMD APM covering its destination, flags, implicit operands and exceptions, next to
the Kraken lines that model it. A row whose architectural result is unresolved for some admitted
operands is narrowed until it is resolved. The kernel proves the chosen `admits` predicate. Its
correspondence to hardware, and to LLVM's decoder, stays in the trusted base (§14).

*Status after PR 2c:* the citation table is in `AsmExtern/Access/Rows.lean` and is
**verified**: every row was checked against the Intel SDM (order number 325462-093US, September
2026) and the AMD APM (Volume 3, publication 24594 revision 3.39, October 2026; Volume 1,
24592 revision 3.25, May 2026), with page references per row. The audit found one disagreement
with Kraken, on an admitted row: after `btc`, the APM leaves ZF undefined while the SDM leaves it
unaffected, and Kraken keeps it. `btc` is therefore removed from `int-v1` (below). It also settled
Q16 in Kraken's favour (the SDM's shift and rotate pseudocode writes the destination at every
count, and the APM's count-0 exception covers only the flags), so a `%cl` count is now admitted at
32 bits. PR 1c's table had been written without consulting the manuals; the rest of it was
confirmed, with its claims made more precise (for example, the count masking of `rol`/`ror`, and
the CF of `sar` at large counts).

| Constructor | Verdict | Restrictions / reason |
|---|---|---|
| `mov` | admitted | reg←reg, reg←imm (W64: full 64-bit, emitted as `movabsq` when outside imm32) |
| `movsx`, `movzx` | admitted | reg, `(w', w) ∈ {(8,16),(8,32),(8,64),(16,32),(16,64)}` |
| `push`, `pop` | rejected | memory access, moves `rsp` |
| `setcc` | admitted | reg, `w = W8` |
| `cmovcc` | admitted | reg source (a memory source is loaded even when the condition is false), `w ≥ 16` |
| `movs`, `stos` | rejected | memory access, depend on DF |
| `lea` | admitted | `w ∈ {32, 64}`. No `%rip` base, no `rsp` index, integer displacement. No memory access (`Semantics.lean:474`) |
| `add`, `adc`, `sub`, `sbb` | admitted | reg dst, reg/imm src |
| `adcx`, `adox` | rejected | ADX: not in x86-64-v1 |
| `inc`, `dec`, `neg`, `not` | admitted | reg |
| `cmp`, `test` | admitted | reg, reg/imm |
| `mul`, `imul1` | admitted | reg (implicit `rax`/`rdx`). Kraken makes the architecturally undefined flags nondeterministic |
| `mulx` | rejected | BMI2 |
| `imul` | admitted | `w ≥ 16`. Two-operand form reg, reg. Three-operand form reg, reg, imm |
| `div`, `idiv` | admitted | reg. `#DE` is `divide_error`, which is `False` in `Effects.All`, so the proof must exclude it |
| `and`, `or`, `xor` | admitted | reg dst, reg/imm src |
| `shl`, `shr`, `sar`, `rol`, `ror`, `rcl`, `rcr` | admitted | reg. Count: an immediate whose masked value is non-zero, or `%cl` at any width. Kraken preserves the flags for a masked count of zero, and makes `rcl`/`rcr` OF nondeterministic for masked counts other than 0 and 1 (`Semantics.lean:642-728`). At 32 bits, Kraken's zero-count path writes the destination, zero-extended, and both manuals agree (Q16, settled in PR 2c: the SDM's pseudocode assigns the destination unconditionally, and the APM exempts only the flags at a zero count). One CPU (AMD Zen 4) was observed to clear the upper half for all nine shift and rotate families at `%cl = 0` and `32` |
| `shld`, `shrd` | admitted | `w ≥ 16`, reg, reg, count as above. For counts greater than the width, Kraken makes both the result and the flags nondeterministic (`Semantics.lean:670-696`) |
| `bswap` | admitted | `w ∈ {32, 64}` (16-bit `bswap` is undefined in the SDM and the APM) |
| `tzcnt` | rejected | BMI1. On older CPUs the encoding executes as `bsf`, with different results |
| `lzcnt` | rejected | LZCNT. Executes as `bsr` on older CPUs |
| `popcnt` | rejected | POPCNT, x86-64-v2 |
| `bsf`, `bsr` | rejected | Kraken leaves the destination unchanged for a zero source (`Semantics.lean:754-765`), which the SDM documents as undefined. A proof could rely on behaviour that is not architectural |
| `btc` | rejected (PR 2c) | the SDM leaves ZF unaffected, the APM leaves it undefined (APM 3 pp. 128-129, Table F-1), and Kraken keeps it (`Semantics.lean:771-786`), so a proof could rely on a ZF that AMD processors need not produce. Its quiet lemma stays proved, for when Kraken makes ZF nondeterministic |
| `xchg` | rejected in milestone 1 | GNU `as` encodes `xchgl %eax,%ecx` and `xchgl %ecx,%eax` identically (`91`), and LLVM prints both as `xchgl %ecx, %eax`. `xchgq %rax,%rax` assembles to `90`, which decodes as `nop`. Admitting `xchg` needs a Kraken lemma that the operand order does not matter, and the exclusion of equal registers. Until then, an exact comparison would reject some correct objects, and an unproved alias would be a gap |
| `rorx`, `shlx`, `shrx`, `sarx` | rejected | BMI2 |
| `cld` | admitted | DF is already clear |
| `std` | rejected | no use without string instructions. Keeps `df = false` syntactic |
| `jcc` | admitted | target is a label of the program |
| `jrcxz` | admitted | 64-bit address size only. rel8 only: an out-of-range target is an assembler error |
| `jmp` | admitted only as `.rel (.sub (.label l) .after_current_instruction)` | indirect forms (`.reg`, `.mem`, other `ConstExpr`) rejected: no indirect branches |
| `call` | rejected | all forms. Leaf routines only (calls need a stack-budget and guard-page story) |
| `ret` | admitted | the one canonical form (`W64`; Kraken ignores the width, `Semantics.lean:828-831`) |
| `nop` | admitted for length 1 only | Kraken's printer renders `nop n` as `nop n` (`PrintATT.lean:137`), which is not a multi-byte NOP |
| `nopalign` | rejected | an alignment directive (`PrintATT.lean:138-139`). GNU `as` fills it with zero or more instructions of its choosing: `.p2align 4` after 4 bytes produced `nopw %cs:(%rax,%rax)` and `nop` |
| `prefetch` | rejected | memory operand |

`xchg` was admitted in the previous revision of this note. Its quiet lemma is proved (§7), so it
returns once the order lemma is.

Every `AvxOperation` (`Syntax.lean:261-300`: `movups`, `vmovups`, `movaps`, `vmovaps`,
`vmovdqa`, `subps`, `addps`, `movdqu`, `movdqa`, `paddd`, `pshufb`, `pshufd`, `palignr`,
`pblendw`, `vmovdqu`, `vmovIn`, `vmovOut`, `vmovq`, `vzeroupper`, `sha256rnds2`, `sha256msg1`,
`sha256msg2`, `vmovdqu32`, `vmovdqa32`, `vpaddd`, `vprord`, `vpsrld`, `vpternlogd`, `vpshufb`,
`vshufps`, `vpermi2q`, `vpermi2d`, `vinserti64x4`) is rejected in `int-v1`. Most are outside
x86-64-v1, and the profile has no vector registers in its ABI. Milestone 5 defines the
float profile's list.

**Operands.** High-byte registers (`ah`, `bh`, `ch`, `dh`) are rejected. Their encodability
depends on the presence of a REX prefix, and nothing needs them. `rsp` (any width) may be read
but never written. Immediates are `ConstExpr.int64` only: no labels in immediates (an absolute
address would need a relocation) and no `before/after_current_instruction`.

**Directives.** `label` is admitted. `byteArray` and `word` are rejected in `int-v1`: no
instruction could read them, and executing a non-empty one is `unimplemented`. Alignment exists
only as `nopalign`, which is rejected. The emitter's own section-start alignment (§9.1) is outside
the routine.

**Control flow.**
- The entry label is the first directive, so the symbol, the layout's start and the routine's
  first byte coincide.
- The last instruction is `ret`. Labels after it are allowed but never referenced.
- No `call`, no indirect `jmp`. Every jump target is a label of the program (closed).
- No written operand is `rsp`, and no admitted instruction changes `rsp` implicitly except `ret`
  (no `push`/`pop`/`call`). So `rsp` is the entry value at every step before a `ret` (§7).
- `ret` may occur more than once (early returns). The first one executed ends the call (§2.2).

**MXCSR, x87, MMX.** No admitted instruction reads or writes MXCSR, the x87 state or MMX
registers. Kraken has no instructions for any of them (`ldmxcsr`, `fninit`, `emms`, …), and
`int-v1` rejects every `AvxOperation`.

**ISA baseline.** Every admitted instruction is in x86-64-v1 (the AMD64 baseline: CMOV, CX8,
FPU, FXSR, MMX, OSFXSR, SCE, SSE, SSE2). The manifest records the profile (shown by `#asm_extern_info`, `AsmExtern/Info.lean`). The table above
is the published capability matrix for `int-v1`.

**Edge-case tests.** The difftest corpus for the admitted shift, rotate and double-shift rows
includes counts of width − 1, width and width + 1, counts whose masked value is zero, and the
9-bit and 17-bit rotate-through-carry cases of `rcl`/`rcr` at 8 and 16 bits.

---

## 7. The access rule (integer profile)

**Rule.** No memory operand anywhere. Before the first `ret`, no instruction issues a data-memory
request, and `rsp` and data memory keep their entry values. The first `ret` issues exactly one
data request, the 8-byte read of the return slot, and transfers to the address it read, with
`rsp + 8` and memory unchanged.

**Check.** Syntactic, on the literal: `rmRd`/`rmWr`/`src` reject `RegOrMem.mem` everywhere, `lea`
takes an address but does not access it, and the instructions with implicit accesses (`push`,
`pop`, `movs`, `stos`, `call`, `jmp` through memory, `prefetch`) are rejected. This is part of
`IntProfile.admits` and is checked by the kernel.

**Connecting the check to Kraken.** A syntactic rule is only as good as our reading of Kraken's
semantics: that `lea` does not call `MachineData.load`, that a register `cmov` does not either,
and so on. Milestone 1 proves, once, that `admits` implies the rule in Kraken's semantics. Data
accesses appear in effect trees as `require_read_access`/`require_write_access`
(`Kraken/Effects.lean:21-45`, called from `MachineData.load`/`store`, `X64/Semantics.lean:256-290`),
and a load that `dmem` cannot satisfy is `nonmem_load`. The previous revision's single
"accesses in the return slot" predicate was wrong: it is false for a `ret` with an empty `dmem`
(Kraken produces `nonmem_load`, which that predicate mapped to `False`), and it did not
distinguish reads from writes, or the `ret` from the other steps. The statements now are
[elaborated]:

```lean
namespace IntProfile

/-- No data-memory request and no `nonmem` effect anywhere in the tree (failures are vacuous). -/
def NoData {Data : Type} : Kraken.Effects Data → Prop
  | .require_read_access _ _ | .require_write_access _ _ => False
  | .nonmem_load .. | .nonmem_store .. => False
  | .require_exec_access _ k => NoData (k ())
  | @Kraken.Effects.undefined _ α _ k => ∀ v : α, NoData (k v)
  | .done _ | .unimplemented _ | .gp_unaligned .. | .divide_error | .unaligned_sp _ => True

/-- Continuation form, for composing steps: if every continuation call made with `rsp` and
`dmem` unchanged issues no data request, then neither does the instruction. -/
def QuietK [Labels] (i : Instr) : Prop :=
  ∀ (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects),
    (∀ s', s'.regs.rsp = s.regs.rsp → s'.dmem = s.dmem → NoData (next s')) →
    (∀ a s', s'.regs.rsp = s.regs.rsp → s'.dmem = s.dmem → NoData (jmp a s')) →
    NoData (i.interp s p next jmp)

/-- One instruction's tree, with `next`/`jmp` closed by `done` (as in Kraken's `step1`). -/
def tree [Labels] (i : Instr) (s : MachineData) (p : Std.Rco Int64) : Effects :=
  i.interp s p (fun s' => .done ⟨s', p.upper⟩) (fun a s' => .done ⟨s', a⟩)

/-- Closed form: no data request, and every successful leaf keeps `rsp` and data memory. -/
def Quiet (s : MachineData) (e : Effects) : Prop :=
  NoData e ∧ Leaves (fun st => st.data.regs.rsp = s.regs.rsp ∧ st.data.dmem = s.dmem) e

/-- An intact return cell loads as an *unsigned* integer whose low 64 bits are `ra`. Kraken's
`Int.ofBytes` is non-negative, so the previous revision's `= some ra.toBitVec.toInt` form is false
for every `ra` with bit 63 set (the review checked `ra = -1`). [proved] -/
theorem retCell_load (ra : Int64) (rsp : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (h : m =⋆ RetCell ra rsp ⋆ R) :
    ∃ i, Mem.loadInt m rsp 8 = some i ∧ BitVec.ofInt 64 i = ra.toBitVec :=
  ⟨_, Mem.loadInt_sep _ rsp 8 R m h (Int.toBytes_length 8 _) (by decide),
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec⟩

/-- The slot at an entry-aligned `rsp`, as one span. -/
def slot (rsp : BitVec 64) (h : rsp.toNat % 16 = 8) : Std.Rco Kraken.AddressBound :=
  ⟨rsp.toFin.castSucc, ⟨rsp.toNat + 8, by have := rsp.isLt; simp only [UInt64.size]; omega⟩⟩

/-- `require_access` splits a wrapping access in two (`Effects.lean:36-45`). At an aligned `rsp`
the slot does not wrap, so it issues exactly one span. [proved] -/
theorem require_access_single {Data} (acc : Std.Rco Kraken.AddressBound →
      (Unit → Kraken.Effects Data) → Kraken.Effects Data)
    (rsp : BitVec 64) (halign : rsp.toNat % 16 = 8) (ok : Unit → Kraken.Effects Data) :
    Kraken.require_access acc rsp 8 ok = acc (slot rsp halign) ok

/-- `ret` from a state satisfying the call precondition: exactly one data request, the read of
the slot, then the transfer to `ra` with `rsp + 8` and memory unchanged. [proved, from
`retCell_load`, `require_access_single` and the tree equality for `ret` under the unsigned load
premise] -/
theorem ret_of_call [Labels] (d : Nat) (R : Mem 64 → Prop) (ra : Int64) (s : MachineData)
    (h : SysV.Call d R ra s) (p : Std.Rco Int64) :
    tree (.regular .W64 .W64 .ret) s p =
      .require_exec_access p (fun _ =>
        .require_read_access (slot s.regs.rsp.toBitVec h.1) (fun _ =>
          .done ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, ra⟩))

/-- A run of directives, each a label or a `QuietK` instruction, issues no data request when its
exit continuation does not. [proved, by induction on the list] -/
theorem directives_noData [Labels] (ds : List (Kraken.Sized Directive))
    (hds : ∀ d ∈ ds, (∃ l, d.directive = .label l) ∨ ∃ i, d.directive = .instr i ∧ QuietK i)
    (s : MachineData) (pc : Int64) (ret : Int64 → MachineData → Effects)
    (hret : ∀ a s', s'.regs.rsp = s.regs.rsp → s'.dmem = s.dmem → NoData (ret a s')) :
    NoData (Directives.interp ds s pc ret)

end IntProfile
```

**What is proved** (in the scratch project, no `sorry`):
- the closed form `Quiet` for every admitted non-`ret` row except `div`/`idiv`, `shld`/`shrd`,
  `btc` and the full-width immediate `mov`, each under exactly the operand premises `admits` imposes: `mov` and the binary operations
  `add`, `sub`, `adc`, `sbb`, `and`, `or`, `xor` (reg destination, reg or imm source, any width),
  `cmp`, `test`, `setcc`, `inc`, `dec`, `neg`, `not`, `cmovcc`, `movzx`, `movsx`, `lea` (any
  width), `jmp` (the admitted form), `jcc`, `jrcxz`, `cld`, `nop 1`, `mul`, `imul1`, `shl`, `shr`,
  `sar`, `rol`, `ror`, `rcl`, `rcr`, `bswap`, and `xchg` (for when it returns). `imul` is two
  lemmas: the two-operand form with a written first operand, and the three-operand form whose
  source is only *read* (`rmRd`, so `imulq $7, %rsp, %rax`, which `admits` accepts, is covered).
  The previous revision's single `imul` lemma assumed a written source and did not cover that
  case;
- `retCell_load`, `require_access_single`, and `ret_of_call`;
- the continuation form `QuietK` for `lea`, `add` and `jcc`, and `directives_noData`. These
  conclude only `NoData`, and only for runs without `ret`, so they are not on the main path below;
- `imm_interp_congr` (§9.2): Kraken reads an immediate only through its truncation to the operand
  width.

**What remains, all obligations of PR 1c** (§17):
- `div`/`idiv` (the kernel reports "deep recursion detected" on the direct `simp` proof; the plan
  is to split on the divide-error branch first), `shld`/`shrd` (`simp` leaves goals open) and
  `btc` (not attempted);
- the full-width immediate `mov` at 64 bits (`movq $2147483648, %rax`, emitted as `movabsq`).
  `admits` accepts it through its first `mov` clause, but the proved binary-operation lemma
  assumes `src`, which limits a 64-bit immediate to imm32, so this case is not yet covered;
- lifting the closed-form lemmas to steps. `Implements` runs `step1`, and Kraken's
  `eventually_of_interp` (`X64/OmniSemantics.lean:67-90`) already reduces a `step1` at a
  positive-size instruction, after its zero-size prefix of labels, to exactly the closed tree
  `tree i s p`. So the `Quiet` lemmas and `ret_of_call` apply directly, and the continuation form
  is not needed;
- the dispatcher from `admits p entry = true` to "every instruction of `p` is a label, a `Quiet`
  row or `ret`";
- the stuttering lemma for a PC outside the program (`directivesAtAddress` gives `[]`,
  `Layout.lean:190`, and `Directives.interp []` returns the same PC, `Semantics.lean:980`);
- the induction from `SysV.Call` to the first `ret`, and the first-return boundary for an
  external `ra` (§2.2).

Together these give the rule along every execution, and with it the first-return boundary of
§2.2: until the first `ret`, `rsp` is the entry `rsp` and memory is unchanged, so the return slot
still holds `ra`, and that `ret` reads it and transfers to it. B5 says that slot is readable. So no
accepted routine can fault on a memory access, whatever its proof relies on.

**What changes later.** Milestones 5 and 8 add data reads (the routine's constants, a borrowed
object's readable footprint) and writes to the reservation `[rsp − d, rsp)`. `NoData` becomes a
predicate listing the permitted spans per kind (read or write), with the full byte span of every
access, including read-modify-write. The `QuietK`/`ret` structure stays.

Milestone 5 adds the first of these (`docs/floats.md` §6.3): reads of the routine's constants, at
`L(%rip)` (placed in the constants by the row lemma) or at an address computed from registers
(an indexed load, placed in the entry memory by the step's `Effects.All` premise, and in the
constants by the proof's bounds goal).

Milestone 8a adds the stack, in `float-v1` only (`docs/stack.md` §3): loads and stores at
`disp(%rsp)` in the reservation `[rsp − d, rsp)`, and loads of the stack arguments
`[rsp + 8, rsp + 8 + 8k)`. The first-return theorem takes the read and write predicates and the
memory invariant as parameters (`FirstReturnF`): reads in the constants, the reservation or the
stack arguments, writes in the reservation, and memory unchanged outside the reservation. `int-v1`
keeps the rule above.

---

## 8. The manifest and the certificate reader

### 8.1 Format

One JSON document per `@[asm_extern]` declaration, produced with `Lean.Json`
(`Lean.Data.Json`, available to lakefiles and executables alike). Version 1:

```json
{
  "schema": "asm_extern.manifest",
  "version": 1,
  "module": ["Demo", "Double"],
  "decl": ["Demo", "Double", "double"],
  "symbol": "asm_extern_Demo_Double_double",
  "profile": "int-v1",
  "isa": "x86-64-v1",
  "emitter": 1,
  "stack": 0,
  "entry": "double",
  "program": [
    ["Kraken.Directive.label", {"str": "double"}],
    ["Kraken.Directive.instr",
      ["Instr.regular", ["Width.W64"], ["Width.W64"],
        ["Operation.lea", ["Width.W64"], ["Reg.low", ["Reg64.rax"], ["Width.W64"]],
          ["AddrExpr.mk",
            ["Option.some", ["RegOrRip.reg", ["Reg64.rdi"]]],
            ["Option.some", ["AddrIndex.mk", ["Reg64.rdi"], ["Width.W8"]]],
            ["ConstExpr.int64", {"int64": "0"}]]]]],
    ["Kraken.Directive.instr",
      ["Instr.regular", ["Width.W64"], ["Width.W64"], ["Operation.ret", ["Width.W64"]]]]
  ],
  "constants": [],
  "signature": {
    "params": [{"lean": "UInt64", "c": "uint64_t", "borrow": false}],
    "result": {"lean": "UInt64", "c": "uint64_t"},
    "cPrototype": "uint64_t asm_extern_Demo_Double_double(uint64_t);"
  },
  "prototype": ["Demo", "Double", "double_prototype"],
  "spec": ["Demo", "Double", "double_spec"],
  "certificate": ["Demo", "Double", "double", "_asm_verified"],
  "inputs": [],
  "source": "# asm_extern emitter 2 …\n",
  "sourceSha256": "…"
}
```

- `program` is the literal of §5.2 as a constructor tree: an array of directives (not a nested
  `List.cons`), each node `[constructor, args…]`. Width indices are kept (`Operation.lea` carries
  `Width.W64`). Type arguments that are fixed by the position (`Instr ConstExpr` on `Directive`,
  the element type of `Option`) are omitted, and the decoder supplies them. Leaves are
  `{"str": s}`, `{"nat": "n"}` (decimal string), `{"int64": "n"}` (the `n` of `BitVec.ofNat 64 n`,
  decimal, `0 ≤ n < 2^64`), `{"u8": "n"}`. Numbers are strings, so no JSON reader rounds them.
  This copy is for tools. The build's input is the literal in the certificate's type (§8.3).
- `prototype` is the executable prototype `P` (§12, check 5).
- `constants` must be empty in version 1. Milestone 5 fills it.
- `inputs` lists every `include_asm` file with the owning package and module, its path relative
  to the package, and the SHA-256 of the bytes actually parsed (§11).
- `source` is the emitter's output for `program` (§9.1). The facet assembles exactly this text.
  The object check compares the object with the certified literal, not with `source` (§9.2), so
  an emitter bug is caught.
- Unknown fields are errors. A reader accepts exactly the versions it knows. Any change to the
  meaning of a field bumps `version`.

*As implemented (PR 1e, `AsmExtern/Manifest.lean`).* Names (`module`, `decl`, `prototype`,
`spec`, `certificate`, and an input's `module`) are arrays of components, each a string or
`{"num": "k"}`, as in the example, not dotted strings, so that private names
(`_private.<M>.0.foo`) and components containing dots round-trip exactly. An entry of `inputs` is
`{"module", "path", "sha256"}`: the module that contains the `include_asm`, the path as written,
which is relative to the directory of that module's source file (the file `include_asm` actually
read), and the digest. There is no package field: a module name identifies its package within a
workspace. The reader recomputes `inputs` from the spec (§11) and derives the C prototype from the
final signature (§10), so neither field is trusted.

### 8.2 Where it is stored, and how the build reads it

The attribute stores the text as a declaration `foo._asm_manifest : String` (a
`noncomputable def` whose value is a string literal), next to the certificate
`foo._asm_verified`. *As implemented:* both are added in the attribute's `withoutExporting`
context, like the other generated declarations of PR 1b, so in a `module` they are in the
`.olean.private` part, and the reader, which imports every part, finds them for public and private
declarations alike (the downstream fixture has both). For a private `foo`, both names are
private (`_private.<Module>.0.foo._asm_manifest`) and exist only in the module's `.olean.private`
part [observed]. The environment extension `AsmExtern.manifestExt` keeps the names, for in-Lean
tools (the difftest generator). `#asm_extern_info foo` (`AsmExtern/Info.lean`) prints a manifest, from the environment or, when it is in the private part of an imported module, from that module's `.olean.private` file, and the build level its build directories show; it is not part of any check.

**The reader process.** `asm_extern_read <request.json> <out-dir>` is an executable of this
package. The facet runs it once per library, as a separate, short-lived process, on every build. It imports the modules with
`importModules`, which gives typed access to every constant, private ones included, and to the
compiler's typed environment queries. It writes owned JSON (§8.3) to a file and exits. Every
module of the library is read, so the library facet requires every module of the library to
build. So:
- no `unsafeCast` and no `EnvExtensionEntry` appears anywhere;
- no compacted-region lifetime question arises in the facet. The regions live in the reader's
  address space, and process exit reclaims them. (The previous revision freed regions in the
  facet after copying strings, and kept region-backed `Name`s alive as map keys. That is gone.)

[elaborated, as a scratch script: importing a `module` file from a non-module importer found
`foo._asm_manifest` and `_private.M1Design.ManifestUse.0.bar._asm_manifest`. It enumerated the
extern registrations `pubf ↦ asm_extern_pubf` and `_private.M1Design.ExtUse.0.privg ↦
asm_extern_privg` with `getExternNameFor`. It read the final impure signatures with
`getImpureSignature?` (§10).]

**Exact artifacts.** Which parts a module has depends on its format: a `module` file produces
`.olean`, `.olean.server` and `.olean.private`, and a legacy (non-`module`) file, such as this
repository's `tests/AsmExternTests/Main.lean`, produces only `.olean`. The facet selects the
parts from Lake's module-format metadata for that module and fetches exactly those facets
(`Build/Facets.lean:160-166`) as job dependencies, rather than testing which files exist. It
passes the reader the exact paths and the hashes from that one build result, and the reader
checks them before importing. In rc2, importing a `module` whose `.olean.private` or
`.olean.server` part is missing fails with "failed to open file …" [observed, by deleting the
parts], so a cache restore that lost a part fails closed. A private attributed declaration, with
the name correspondence of §8.3 checked end to end, is in `tests/downstream` (`myAndPriv`).
(The scratch probes used a hand-written private extern and a manifest whose `decl` field was not
the private name, so they show lookup, not correspondence.)

*As implemented (PR 1e).* The request lists every module of the library (audited) and every
module they import, transitively, outside the toolchain (Lake's `transImports`), so the proof
dependencies in other packages are included. The facet takes the parts from each module's
`elabArts` build result: `.olean` only for a legacy module, all three for a `module` (`isModule`).
It requires each part to exist and to have the hash Lake recorded for that build result. The
reader requires exactly that set of parts for the module's format, computes each part's SHA-256
(recorded in the inventory, for the binding of PR 1f), and imports the library's modules with
`importModules (arts := …)`, with the search path set to the toolchain's `lib/lean` only:
`LEAN_PATH` is not consulted, so a dependency missing from the request fails the import rather
than resolving to another copy, and every module not in the request must come from the
toolchain's directory. A part that is missing fails with "asm_extern: module `M`: the part
`.olean.private` (…) is missing". Lake itself rebuilds a part that is missing before the facet
runs (the parts are outputs of the module's build), so that fixture runs the reader directly on
the facet's request with the part removed; so do the fixtures for a wrong set of parts and a
missing dependency. A part changed after its build (with Lake's recorded hash left as it was) is
caught by the facet.

### 8.3 Correspondence checks

For each module, the reader computes three sets of declarations, and requires them to be equal:
- `E`: the declarations of the module that have an extern registration (`getExternNameFor env
  `c X`) whose symbol starts with `asm_extern_`, the reserved prefix. *As implemented:* every
  `standard` extern entry of the module (any backend) must be a canonical C identifier
  (`[A-Za-z_][A-Za-z0-9_]*`), since Lean writes it into the C file verbatim and `" asm_extern_x"`
  would otherwise name `asm_extern_x` without starting with the prefix; an `inline` entry may not
  mention the prefix; and no `@[export]` name may use it. *As implemented (PR 1f):* every stored
  export name must also be a single canonical C identifier (an atomic name `[A-Za-z_][A-Za-z0-9_]*`).
  `@[export]` checks this when it parses its argument, but the C emitter writes the stored name
  verbatim (`EmitC.lean`, `toCName`), and an entry added to the attribute's state by hand need
  not be one (`ExportRaw`, §13);
  *As implemented (PR 1e), inline patterns.* Lean pastes an `inline` pattern into the caller's C
  with each `#N` replaced by an argument (`ExternAttr.lean:88-97`), so a pattern can otherwise
  reach the preprocessor and rename the routine for every later reference in that C file (for
  example digraphs that `#define` a macro pasting the symbol together, then
  `_Pragma("redefine_extname …")`). Outside the toolchain, an inline pattern may not contain:
  `#` other than an argument placeholder `#N`; the digraph `%:`; the trigraph `??=`; a backslash;
  a newline or carriage return; `_Pragma` or `__pragma`; `asm` (which also covers `__asm`,
  `__asm__` and the reserved prefix in every spelling); and the reserved prefix itself.
  *As implemented (PR 1f), the expression filter.* A pattern must also pass a token and
  parenthesis filter meant to keep it a single C expression. It is a filter on substrings, not a
  C parser, and an expression it allows can still call functions with side effects: no `{`, `}` or `;` (which could close the caller's
  function and open file-scope C), no `"` or `'` (string and character literals, which could
  spell the reserved prefix in pieces, `"as" "m_extern_…"`, and so name a routine through
  `__attribute__((weakref(…)))` or an `asm` label), no `__attribute__`, `__declspec`,
  `__extension__` or `typeof` (`__typeof__` included), and balanced parentheses. So a pattern
  is built from identifiers, numbers, operators, parentheses, commas and `#N`. This applies to
  every module the reader reads outside the toolchain (the whole import closure, as above). The
  red team's pattern that closed a boxed wrapper, declared a `weakref` alias of a routine and
  defined a C function calling it with another prototype, and its variant with a constructor
  that patched the routine at startup, are rejected here (`InlineStatement`; §13);
- `C`: the `X` for which `X._asm_verified` exists;
- `M`: the `X` for which `X._asm_manifest` exists.

*As implemented (PR 1e), the modules checked.* These checks, and the per-routine checks below,
run on every module of the request: the library's own modules and every module outside the
toolchain that they import, including the modules of a library without the facet. Only the
library's own modules get records. The modules linked into an image but not imported by an audited
library are the image check's: *as implemented (PR 1f)*, it runs the reader on every module linked
into the image (all audited), and checks every caller C file's prototypes against the result
(§9.3).

Then, for each `X`:
- `X._asm_verified` is a theorem (`ConstantInfo.thmInfo`), and its type is *equal* (up to binder
  names, `Expr.eqv`) to the type the reader reconstructs from the manifest:
  `@AsmExtern.Certified α inst lit elit (.const X []) (.lit (.natVal n))`. Here `α` is built from
  `signature`, `inst` is the canonical `SysVFn` instance term for `α` (the same builder as §12,
  check 5), `lit` is `reifyProgram` of the manifest's `program`, `elit` is the string literal
  `entry`, and `n` is `stack`. The reader matches the whole application once;
- **the proof policy, on this exact theorem.** The reader walks the dependency closure of
  `X._asm_verified` in its imported environment, with no precomputed summaries, and requires that
  the only axioms in it are `propext`, `Classical.choice` and `Quot.sound`. The attribute's own
  audit (§12) only covers certificates the attribute produced. A hand-written registration with a
  matching manifest and certificate never runs that code, so the reader repeats the audit on what
  it selected;
- **the prototype.** `X` is a definition whose value, after eta-reduction, is the constant named
  by the manifest's `prototype`, and `X` has exactly the extern entries the attribute produces
  (one `standard all` entry, `S`);
- the extern symbol of `X` is `X.mangle "asm_extern_"`, equal to the manifest's `symbol`, and
  symbols are unique across the library;
- `decl = X` and `module` is this module.

The reader then emits, for each routine, the **expected-object record**: the symbol and the
**certified literal**, which is `unreifyProgram` applied to `lit`, the first explicit argument of
`Certified` (application argument index 2, after `α` and `inst`). The object check takes that
literal as its input (§9.2). A manifest without a certificate, a certificate without a
registration, or a hand-written `@[extern "asm_extern_…"]` with neither, fails the set equality.
A fault that changes an operand in both the manifest's `program` and the emitted `source` fails
here, at the type comparison. A fault in `source` alone fails in the object check.

**Outputs, in production order.**
1. The reader writes the library's **inventory** (symbols, owning modules, certificate names and
   type hashes) and the expected-object records. These are derived from certificates only.
2. After a successful comparison, `asm_extern_objcheck` writes the **evidence** for its routine:
   the object's hash, the size of `.text.S` and its bytes. Nothing writes evidence for an object
   that has not been compared.
3. `ld -r` aggregates the routine objects. The facet records, per routine, which member of the
   aggregate carries its `.text.S`, so the image check can tie a linked input section back to its
   evidence (§9.3).

All three are declared build outputs of the facet, so a cache restore must produce them.
*As implemented (PR 1e):* none of them is cached; all are regenerated on every build (§1.1).
1. The reader writes the inventory (version 2): the configuration it was given, the SHA-256 of
   every imported part, the SHA-256 of each module's records, and the routines. The module facet
   reads the inventory and its module's records once each, requires the records' digest to be the
   inventory's, and checks the records' schema, version and module, that each routine's
   certificate is `X._asm_verified` and its symbol `X.mangle "asm_extern_"`, that the expected
   object is for that symbol, and that the routines are exactly the inventory's for the module.
   The records' digest is part of the facet's trace.
2. The object check reads the object once and runs the tools on a private copy of those bytes;
   the evidence records the SHA-256 of exactly those bytes. Before `ld -r`, the facet requires
   each member object to still have that digest.
3. After `ld -r`, the aggregate check (`asm_extern_objcheck --aggregate`) requires every member
   to still have its evidence's digest, and the aggregate to contain exactly the checked routines:
   one `.text.S` per routine, with exactly the checked bytes, alignment 16 and flags `AX`; the
   empty `.text`, `.data`, `.bss` and `.note.GNU-stack`; the symbol and string tables; no other
   section (no relocations); and as symbols only local section symbols and each `S`, `GLOBAL
   HIDDEN FUNC` at offset 0 of `.text.S`, covering it. Only then does it write the member record
   (`members.json`): the aggregate's SHA-256 and, per routine, its section and member object with
   the member's digest. The facet's trace is the aggregate's digest, the records' digest and the
   configuration.

---

## 9. The emitter, the object check and the linked-image check

### 9.1 The emitted text

Kraken's `toATT` is not used. `Emit.lean` is a printer for exactly the admitted forms of §6.2, with
a version number (`emitterVersion = 2` since PR 1f, which added the SHSTK note of §9.5; recorded
in the manifest and the build trace). For symbol
`S` and labels numbered in order of definition (the entry label is number 0), the file is:

```
# asm_extern emitter 2: `double` in module `Demo.Double`. Generated; do not edit.
	.section	.text.S,"ax",@progbits
	.p2align	4
	.globl	S
	.hidden	S
	.type	S,@function
S:
.LS_0:
	<instructions and labels>
.LS_end:
	.size	S, .LS_end-S
	.section	.note.GNU-stack,"",@progbits
	.section	.note.gnu.property,"a",@note
	<the SHSTK property note of §9.5>
```

- **One section per routine**, `.text.S`. The `.p2align 4` is the first directive of a fresh
  section, so it emits no bytes and only sets the section's alignment (`sh_addralign = 16`,
  confirmed with `as`). The routine is the whole section, one contiguous block starting at `S`,
  which is what Kraken's single-base layout describes. Constants (milestone 5) go after the code
  in the same section.
- **Labels.** The entry label is emitted as `S:` followed by `.LS_0:`. Every other label `k`
  becomes `.LS_k`, and *every* reference, including jumps back to the entry, uses the `.L` name.
  So no label of the program can capture an outside symbol (a label named `memcpy` becomes
  `.LS_3`), and no branch targets a global symbol, which could otherwise need a relocation.
- **Visibility `hidden`.** `S` is global, so that the other objects of the same link can call
  it, but hidden, so it is not exported from the final ELF component and binds locally within it
  (§9.4). The previous revision chose `protected` to allow calls from other shared libraries.
  `protected` binds references *from within the defining component*, but a caller in another
  component can still resolve the name elsewhere, and checking the provider's bytes cannot detect
  that. Cross-component calls are out of the milestone-1 guarantee (§1).
- **CET.** No `.note.gnu.property` section in this revision. §9.5 adds a SHSTK-only property note
  once its proof obligation is met.
- **Instructions**, one per line, a tab, the mnemonic, a tab, the operands:

| Form | Text |
|---|---|
| sized operations (`mov`, `add`, `adc`, `sub`, `sbb`, `and`, `or`, `xor`, `cmp`, `test`, `inc`, `dec`, `neg`, `not`, `mul`, `imul`, `div`, `idiv`, `shl`…`rcr`, `shld`, `shrd`, `btc`, `bswap`, `lea`) | mnemonic + `b`/`w`/`l`/`q` always, AT&T operand order (`addq $-5, %rax`, `cmpq %rsi, %rdi` for `cmp rdi rsi`) |
| `mov` W64 with an immediate outside imm32 | `movabsq $i, %r` |
| `movsx`/`movzx` | `movs{w'}{w}`/`movz{w'}{w}` (`movsbq`, `movzwl`) |
| `cmovcc`, `setcc`, `jcc` | `cmov{cc}{w}`, `set{cc}`, `j{cc}` with Kraken's condition names (`o no c nc z nz be a s ns p np l ge le g`) |
| `imul` three-operand | `imul{w} $i, %src, %dst` |
| shift counts | `$n` or `%cl` |
| `lea` address | `disp(%base,%index,scale)` with 64-bit register names, scale always written, `disp` decimal and omitted when 0. No base: `disp(,%index,scale)`. Neither: `disp` |
| `jmp`, `jrcxz` | `jmp .LS_k`, `jrcxz .LS_k` |
| `ret`, `nop`, `cld` | `ret`, `nop`, `cld` |
| immediates | `$` + signed decimal of `i.toInt` |

The facet assembles with
`as --64 -mx86-used-note=no --fatal-warnings -o S.o S.s`. The flags are explicit because
distributions configure defaults differently: this machine's `as` 2.41 adds a
`.note.gnu.property` by default (`-mx86-used-note=yes`). `--fatal-warnings` turns a truncated
immediate into an error. There is no preprocessor, and the file ends in lowercase `.s`.

### 9.2 The object check

`asm_extern_objcheck <expected.json> <S.o>` is a Lean executable of this package. It imports
Kraken and the program decoder. The facet runs it after assembling each routine. Its program input
is the certified literal from the reader (§8.3), not the manifest's `program` and not `source`. It
uses `llvm-objdump` (the LLVM MC disassembler, independent of GNU `as`) and
`llvm-readobj --elf-output-style=JSON` (both present in LLVM 15 here). Every condition below must
hold, or the build fails:

1. **File.** ELF64, `EM_X86_64`, `ET_REL`.
2. **Sections.** The null section header at index 0 (`SHT_NULL`), then exactly: `.text.S`
   (`SHT_PROGBITS`, flags exactly `SHF_ALLOC|SHF_EXECINSTR`, alignment 16), `.note.GNU-stack`
   (size 0, no flags), `.symtab`, `.strtab`, `.shstrtab`, and `.text`, `.data`, `.bss` with size 0
   (`as` always creates them). Nothing else: in particular no `.rela*`, no `.eh_frame`, and (in
   this revision) no `.note.gnu.property`.
3. **Symbols.** Besides the null symbol, exactly one: `S`, `STB_GLOBAL`, `STT_FUNC`,
   `STV_HIDDEN`, in `.text.S`, value 0, size equal to the section size.
4. **Relocations.** None.
5. **Decoding.** Let `D = [(o₁, b₁, i₁), …, (oₘ, bₘ, iₘ)]` be `llvm-objdump -d` of `.text.S`:
   offsets, raw bytes and instruction text. Let `J = [j₁, …, jₙ]` be the `.instr` directives of
   the certified literal, in order. Then:
   - `m = n`, `o₁ = 0`, `oₖ₊₁ = oₖ + |bₖ|`, and `oₘ + |bₘ| =` the section size. No byte is
     outside a decoded instruction, and none is decoded twice;
   - `b₁ ++ … ++ bₘ` equals the section's contents as read by `llvm-readobj --section-data`.
     So the decoder skipped nothing;
   - no `iₖ` is `(bad)` or unknown;
   - the physical layout (§4) gives instruction `k` size `|bₖ|`. It must be a `WellFormedLayout`,
     and it gives every label its address;
   - for every `k`, `canon(parse(iₖ)) = canon(resolve(jₖ))`, where `parse` reads llvm-objdump's
     AT&T syntax, `resolve` replaces each label in `jₖ` by its address in the physical layout, and
     `canon` is the comparison representation below.

**The comparison representation.** Exact `DecidableEq Instr` after disassembly cannot work,
because the encoding forgets distinctions that Kraken values keep. With `as` 2.41 and
`llvm-objdump` 15:

| Source | Bytes | LLVM prints |
|---|---|---|
| `addb $255, %al` / `addb $-1, %al` | `04 ff` (both) | `addb $-1, %al` |
| `movl $-1, %edx` / `movl $4294967295, %edx` | `ba ff ff ff ff` (both) | `movl $4294967295, %edx` |
| `shlq $1, %rax` | `48 d1 e0` | `shlq %rax` (no count) |
| `xchgq %rax, %rax` | `90` | `nop` |
| `xchgl %eax, %ecx` / `xchgl %ecx, %eax` | `91` (both) | `xchgl %ecx, %eax` |

`canon` is a separate type of normalised instructions. It differs from `Instr` exactly here:
- **Immediates** are the effective operand bits, `i.toBitVec.truncate w.bits` at operand width
  `w`, for `Operand.imm` sources and for `mov`. This is justified, not assumed: Kraken reads an
  immediate operand only through that truncation (`Semantics.lean:360-366`), and
  `imm_interp_congr` proves it [elaborated, proved]:

  ```lean
  theorem imm_interp_congr {w : Width} [Kraken.Labels] [AddressSize] (i j : Int64)
      (h : i.toBitVec.truncate w.bits = j.toBitVec.truncate w.bits)
      (s : MachineData) (p : Std.Rco Int64) (ret : w.type → MachineData → Kraken.Effects MachineData) :
      Operand.interp (w := w) (.imm (.int64 i)) s p ret = Operand.interp (.imm (.int64 j)) s p ret := by
    cases w <;> simp_all [Operand.interp, ConstExpr.interp!]
  ```

  The analogous lemma for the other immediate positions (the `imul` three-operand immediate, the
  `btc` bit index) lands with them, and positions without one compare exactly. At 64 bits, the
  subset allows only imm32 values (except `movabsq`), so the sign extension the encoding performs
  gives back the same 64-bit value.
- **Shift counts** are the 8-bit count Kraken reads (`ShiftCountExpr.interp` takes the low 8
  bits, `Semantics.lean:385-391`), with the implicit count made explicit: the `D1` forms that LLVM
  prints without a count parse as count 1.
- **Widthless forms** (`ret`, `jcc`, `jmp`, `jrcxz`, `cld`, `nop`) carry no width. The subset
  fixes their index to `W64` (§6.1), so this loses nothing.
- **Branch targets** are instruction-boundary offsets in the physical layout. A target that is
  not the offset of a decoded instruction, or of a trailing label, is an error.
- **Everything else** compares exactly. In particular there is no alias handling: `xchg` is
  outside `int-v1` (§6.2), and any other alias that turns up is a rejection until its
  equivalence is proved in Kraken. `--fatal-warnings` stays. The `immFits` ranges are tightened
  only where a measured assembler restriction requires it (Q13).

`parse` accepts only the forms that the emitter can produce, in LLVM's spelling (for example,
`leaq (%rdi,%rdi), %rax` for scale 1, `retq` for `ret`, the `# imm = …` comment dropped). It
rejects everything else.

6. **Constants** (milestone 5): byte-for-byte equality of the data after the last instruction.

*As implemented (PR 1e).* `asm_extern_objcheck` reads the object once, checks the ELF header on
those bytes, and runs `llvm-readobj` and `llvm-objdump` on a private temporary copy of the same
bytes, so every condition above is about one byte string, whose SHA-256 the evidence records.

Measured on a sample (with `as` 2.41 and `llvm-objdump` 15): `jmp .LS_1` to the next instruction
assembled as `eb 00`, and `jne` back to the entry as `75 f6`, both resolved by `as` with no
relocation. `movq $-1, %rdx` became `48 c7 c2 ff ff ff ff`, and `$81985529216486895` became
`movabsq` (`48 b9 …`).

### 9.3 The linked-image check

`asm_extern_imagecheck <request.json>` is an executable of this package. It runs as a build
step wherever the final-image guarantee is claimed: on the test executable and the fixture
executables and shared library in CI, and downstream through `lake run asm_extern_imagecheck
<target>…`, which performs the checked link invocation of §3.4 for the named executables and
shared libraries (`LIB:shared`), and checks them.
A build that did not run it is *object-checked* (§1), and the manual says so. Inputs are the ELF,
the inventories, expected-object records and evidence files of every library linked in (§8.3),
and the link map (`-Wl,-Map`, which the script adds). The image must have a `.symtab`; a stripped
image is reported as "cannot be image-checked".

**Which routines.** The set of routines to check is derived from the link map, not from the
symbol table: every retained input section named `.text.asm_extern_*`, with the input object and
aggregate member it came from. Each must be the `.text.S` of a facet object whose evidence and
`ld -r` member record (§8.3) identify it, for the module that owns `S` in the inventories.
Stripping or renaming symbols therefore cannot empty the check. A routine whose section was
garbage-collected is not defined in the image, and then nothing that survives into the final
image may reference it: no symbol of the image (defined or undefined, in `.symtab` or `.dynsym`)
names it. A reference from an input section that the linker removes too (the symbol trace lists
it, since it is traced before garbage collection) is not one.

For each such routine `S`:
- **Symbol.** `.symtab` has exactly one definition of `S`, `STT_FUNC`, with the size from the
  evidence file, at the address where the link map placed the section, and locally bound: either
  `STB_LOCAL` (what GNU `ld` 2.41 produces for a hidden function in a shared library or PIE) or
  `STB_GLOBAL` with `STV_HIDDEN` in an `ET_EXEC` (what it produces for a static executable)
  [both observed]. The toolchain's LLD, which links Lean images, produces `STB_LOCAL` with
  `STV_HIDDEN` in all three (PIE, shared library, and `-no-pie` `ET_EXEC`) [observed, PR 1f].
  `.dynsym` has no entry for `S`, defined or undefined.
- **Bytes.** Translate `[S, S + size)` through the program headers by `p_vaddr`: it lies entirely
  inside the file-backed part (`p_vaddr … p_vaddr + p_filesz`) of exactly one `PT_LOAD` segment,
  with `PF_X` set and `PF_W` clear, and no other `PT_LOAD` segment's memory range
  (`p_vaddr … p_vaddr + p_memsz`) overlaps it. The bytes found at the corresponding file offset
  equal the evidence file's section bytes, which are relocation-free in `int-v1`.
- **Loader writes.** Dynamic relocations are read through `PT_DYNAMIC` (`DT_RELA`/`DT_RELASZ`,
  `DT_JMPREL`/`DT_PLTRELSZ`), not by section name. Each relocation type must be in a table of
  supported types with a fixed write width (`RELATIVE`, `64`, `GLOB_DAT`, `JUMP_SLOT`: 8 bytes;
  `DTPMOD64`, `DTPOFF64`, `TPOFF64`: 8 bytes), and its write span
  `[r_offset, r_offset + width)` must not overlap `[S, S + size)`. Every other type is rejected as
  unsupported in milestone 1, rather than skipped: in particular `R_X86_64_COPY`, whose size is
  that of its symbol, `IRELATIVE`, a `DT_REL` table, `DT_RELR` (packed relative relocations, which
  GNU `ld -z pack-relative-relocs` produces) and `DT_TEXTREL`.
- **Binding.** No dynamic relocation of any type names `S`.

And for the image as a whole: every `asm_extern_*` symbol that the image defines or references,
in `.symtab` or `.dynsym`, belongs to a checked routine, and none is undefined (§9.4).

What it cannot see is listed in the manual: whether a caller's *code* passes the right registers
(that is the C compiler and §3.4, B7), which Lean calls compile to a transfer to `S` (§1), and
whether the loader maps the bytes as the file says.

*As implemented (PR 1f, `AsmExtern/ImageCheck.lean`, `AsmExternTools/ImageCheck.lean`).* The
request names the image, the link map, the linker's standard output, the reader's output for every
module linked into the image (its inventory and per-module records, each checked against the
digest the inventory lists), the inventories of the libraries whose aggregates were linked (whose
routines for each aggregate's module must be the scan's), the aggregates with the digests linked
(each with its member record and, per routine, its evidence, whose object digest must be the
member's), and the caller objects with their C files. The image is read once; its SHA-256, in the
record, is of those bytes. Deviations from the text above, all conservative:
- The linker is the toolchain's LLD (`leanc` passes `-fuse-ld=lld`), not GNU `ld`. The link map
  is LLD's (one line per input section: address, size, alignment, `file:(section)`), the removed
  sections come from `--print-gc-sections`, and provenance from `-y S` ("`file`: definition of
  `S`" or "reference to `S`"). The map gives no member of an aggregate; the member is taken from
  the member record, and each `.text.S` of each linked aggregate must be either placed or reported
  removed.
- **Provenance** (a check the text above implies but does not list): the symbol trace must show
  exactly one definition of each retained `S`, from its module's checked aggregate, and every
  reference must come from a checked caller object. Every caller's C file must use only routines
  of the image's modules, each declared exactly once, with exactly the reader's C prototype
  (§8.3's image-wide correspondence, §10 part 3, for every linked module).
- The loader-write table also accepts `R_X86_64_64` and `R_X86_64_RELATIVE` and rejects
  `IRELATIVE`, `COPY` and every type not listed, `DT_REL`, `DT_RELR` and `DT_TEXTREL`
  (`DF_TEXTREL` included); `DT_PLTREL` must be `DT_RELA`.
- A routine discarded by `--gc-sections` is recorded as discarded; a reserved symbol of the image
  that is not a retained routine (including one only referenced) is rejected.
- **Completeness.** Every routine of every module linked into the image (from the reader's run on
  all of them) is in the record: retained (placed by the map) or discarded (its `.text.S` reported
  removed from its module's linked aggregate). A routine of a module whose aggregate is not
  linked, for example because its library's native facets omit `asm_extern.o`, is an error, not
  an omission: "`S` is a routine of `M`, which is linked into `X`, but the `asm_extern.o`
  aggregate of `M` is not". The replay requires the same set (§5.5).
- **Link inputs.** Every object of the link must be a native facet result of a module linked into
  the target, fetched by the same job: its C object (`o`, `o.export`, `o.noexport` and the `c.o`
  forms, and `asm_extern.facetcheck` and `.export`, which return those of `AsmExtern`'s modules,
  §11), or its `asm_extern.o` aggregate. Anything else, a `moreLinkObjs` input (an object or
  archive, a leftover aggregate from an earlier build, an archive with Lean objects), another
  native facet, or an object at another path (such as an artifact-cache path the job did not
  return), is rejected: "the link input `o` is not a native object of a module linked into `T`".
  Extern libraries and `moreLinkLibs` (including the dynlibs of `precompileModules`) are rejected
  too. So the supported link has no inputs other than C objects and aggregates the image check
  can attribute, check the configuration of (by package and library, not by library name:
  two packages may each have a library `Caller`) and recompile. (Plain C objects through
  `moreLinkObjs` are not supported either; they would need §3.4's recompilation, which is only
  defined for Lean's own C files.)
- **Binding the aggregate to its check.** The `asm_extern.o` facet writes, beside each aggregate,
  `binding.json`: the aggregate's digest, and the path and SHA-256 of the reader record of the
  module, the library inventory, the member record and each routine's evidence file it was
  checked against. The image check requires the binding to be the aggregate's (path, module,
  digest), the member record and evidence to have the bound digests, the bound inventory to be one
  of the image's library inventories, still with the bound digest, and to list the bound record
  digest for the module, and the bound record digest to be the one that the image's own reader
  run gives for the module ("the aggregate `P` was checked against other records of `M` … : it
  is not the current build's").
- **Link inputs' symbol tables.** The symbol trace (`-y`) is not relied on for provenance: LLD
  does not report a weak definition that loses to the checked one, nor the references from the
  object that holds it. So the image check reads the symbol tables (`.symtab` and `.dynsym`) of
  every input that the linker's input trace (`--trace`) lists, and of every member of an archive
  that has a name the trace lists. A checked aggregate may have only definitions of its own
  routines; a checked caller object only global undefined references (not weak), each to a
  routine that its C file names as an identifier, whose prototype is then checked; every other
  input may have no symbol with the reserved prefix at all, defined or undefined, at any binding.
  The trace must list every checked aggregate and caller object.
- **Callers' references.** Each reference in the symbol trace from a caller object must be to a
  routine that the caller's C file declares, with the reader's prototype ("`f` references `S`, but
  its C file `c` does not declare it"); a C file that uses a routine without its prototype is
  rejected.
- **Target identity.** The image of a target is written to
  `.lake/build/asm_extern/image/<kind>/<package>/<name>/` (`<kind>` `exe` or `shared`, each
  component escaped), so `Foo:shared` and an executable `Foo_shared` do not share a directory,
  and the record holds the target's kind, package and name, which the replay checks (§5.5). The
  image itself is in the `elf/` subdirectory, so an executable named `image.json` or
  `replay.json` does not collide with a record. A shared library whose library has `moreLinkLibs`
  or whose package has extern libraries is rejected, as for executables. Before a check runs,
  the target's directory is removed, so a check that fails leaves no record.
- **`LIB:shared` and the libraries it imports.** Lake's own link of a shared library
  (`LeanLib.recBuildShared`) also links the shared libraries of the libraries that its modules
  import. The checked link does not do this, on purpose. It links only the native objects of the
  library's own modules, which are the modules it scans, recompiles and checks. A call from the
  checked shared library into an imported library's code is therefore a call into another
  component (§9.4), outside the guarantee. For a routine, that call is a reference to an
  `asm_extern_*` symbol that the image does not define, and the image check rejects it (§9.4).
  To cover such a routine, link its module into the same component, for example in an
  executable that imports both libraries.

### 9.4 Binding, and what is diagnosed

The milestone-1 guarantee covers native transfers to a definition that binds locally in the same
final ELF component (§1). `.hidden` gives that for executables, shared libraries and static
links: every reference from an object of the same link resolves to the one definition, and the
symbol is not exported, so nothing outside can interpose on it or reach it by name. What is
outside, and how it fails:
- **Another component.** A shared library or executable that references `asm_extern_S` without
  linking the defining object has an undefined `S`. The image check rejects it:
  "imagecheck: `libB.so` references `asm_extern_S` from another component; calls across shared
  libraries are not covered (link the defining library's objects into this component)". At
  runtime, without the image check, the call fails to resolve, or binds to whatever else defines
  that name, which is exactly the case the guarantee excludes. The dynlibs of precompiled
  modules (`precompileModules`) are such components.
- **Direct versus indirect transfers.** Not checked, and not needed for the guarantee: an
  indirect `call` through a pointer to `S`, made under SysV from the same component, also meets
  B1–B13 and is covered. (The previous revision proposed a relocation check on caller objects as
  evidence of direct entry. The review showed that `lea S(%rip), %rax` produces the same
  `R_X86_64_PC32` relocation as a call, so that check proved nothing. It is dropped.) Indirect
  entry matters only under IBT, which is out of scope (§9.5).
- **The interpreter.** The interpreter has no native implementation for the hidden symbol.
  `#eval` of a term that names `foo` warns that the assembly is not run and uses the prototype in
  its place (`AsmExtern/Eval.lean`; the attribute records the prototype in `prototypeExt`);
  `#reduce` warns likewise. `#eval` of a term that calls `foo` through another definition is
  refused when the definition's body is visible (the same module), and otherwise fails with Lean's
  "could not find native implementation" error. None of this is covered by the guarantee: the
  interpreter runs Lean code only. Running the checked assembly under `#eval` was tried and not
  adopted: a shared object combining the module's C and its checked `asm_extern.o`, loaded through
  Lake's `dynlibs`, works, but the image check would run at every editor file setup, and it works
  only outside the defining library.

Fixtures *(build)*:
- a provider shared library with a routine and its Lean callers, and a consumer executable that
  defines a competing `asm_extern_S` of its own. The provider's internal calls still run the
  checked routine (asserted by output), and the image check passes for the provider;
- a consumer that calls the provider's `asm_extern_S` through the PLT, and one that reaches it
  through a `GLOB_DAT` GOT entry. The consumer objects are built by a C fixture outside Lake's
  configuration check, so that the image check is what rejects them, and it does;
- a static link of two modules from different packages: accepted, with the routine symbols
  `GLOBAL HIDDEN`.

*As implemented (PR 1f, `tests/image-fixture`, `tests/downstream`).* The provider is the shared
library `Routines:shared`, image-checked; its exported `provider_inc` calls the routine. The
consumer executable, built with the system C compiler, defines its own `asm_extern_Routines_inc`;
it prints that `provider_inc(41)` is 42 (the checked routine) and its own function gives 1041, and
its own image check rejects it (a reserved symbol that is not a checked routine). The PLT and GOT
consumers are shared libraries with an `R_X86_64_JUMP_SLOT` and an `R_X86_64_GLOB_DAT` naming the
routine, both rejected as references from another component. The two-package link is
`tests/downstream` (routines from `Downstream` and from this repository's `AsmExternTests`),
image-checked and run in CI; LLD gives the routines `LOCAL HIDDEN` there (§9.3), and the
`-no-pie` (`ET_EXEC`) relink of the image fixture is accepted too. A fully static Lean executable
is not built: the toolchain links glibc dynamically.

### 9.5 CET

`-mx86-used-note=no` controls the `ISA_1_USED` and `FEATURE_2_USED` properties only.
`GNU_PROPERTY_X86_FEATURE_1_AND` (IBT, SHSTK) is a separate property. GNU `ld -z ibt` and
`-z shstk` set it on the output even when no input carries it [observed by the review, for both
properties at once]; with the toolchain's LLD, which links Lean images, the options are
`-z shstk` and `-z force-ibt` (LLD does not accept `-z ibt`) [observed, PR 1f].
So linking an unmarked facet object does **not** by itself clear the output's
marking. Policy:
- **SHSTK.** An `int-v1` routine returns with a single `ret` to the address in its return slot
  (§7). With B13 (the incoming shadow-stack entry equals `ra`), that is exactly what a shadow
  stack checks. In PR 1f, after 1c's first-return proof, the emitter adds a `.note.gnu.property`
  with `FEATURE_1_AND = SHSTK` to every routine object, *and to the empty object* of a module with
  no routines (an unmarked input clears the property in a default link). The object check then
  requires exactly that note, byte for byte, and fixtures check `ld -r` aggregation, the empty
  object, and forced links. Before 1f, an output that `-z shstk` forces to SHSTK still runs the
  routine correctly under B13, by the same argument, once 1c is proved; the image check reports
  the marking either way.
- **IBT.** Out of the milestone-1 guarantee. Routines have no `endbr64`, and nothing here
  establishes that a routine is entered only directly (§9.4). The image check reports an output
  marked IBT (by `-z ibt` or by its inputs) as "IBT-marked image: asm_extern routines have no
  `endbr64`; indirect entry under IBT is not supported", and such an image is not image-checked.
- Tests link with the default `ld` settings and with `-z shstk` and `-z ibt` forced, and check the
  output's properties and the image check's verdict in each case.

*As implemented (PR 1f).* The emitter (version 2) appends the note, one `NT_GNU_PROPERTY_TYPE_0`
entry with `FEATURE_1_AND = SHSTK` (32 bytes, 8-aligned), to every routine source and to the
empty object. The object check requires a section `.note.gnu.property` of exactly those bytes, and
the aggregate check requires it in the aggregate too. `tests/objcheck/cli.sh` checks that `ld -r`
of two marked routines keeps SHSTK, that an aggregate with an unmarked member is rejected, and
that the empty object is accepted with the note and rejected without it, and that an aggregate
whose note is present but not exactly the SHSTK note (IBT and SHSTK) is rejected.
`tests/image-fixture` relinks the checked image: the default link is accepted and unmarked
(Lean's C objects carry no note), and `-z force-ibt` is rejected as IBT-marked. That a link
forced with `-z shstk` is accepted and marked is a standalone checker fixture (the relink run
directly, then the checker on its request): the supported Lake invocation rejects that link flag
(`moreLinkArgs` must be empty, §3.4), so no supported build produces such an image.

---

## 10. Signature checks

**Supported types and register banks (int-v1).**

| Lean type | C type (`EmitC`) | LCNF pure type | LCNF impure type | Width in `Holds` |
|---|---|---|---|---|
| `UInt8` | `uint8_t` | `UInt8` | `UInt8` | 8 |
| `UInt16` | `uint16_t` | `UInt16` | `UInt16` | 16 |
| `UInt32` | `uint32_t` | `UInt32` | `UInt32` | 32 |
| `UInt64` | `uint64_t` | `UInt64` | `UInt64` | 64 |
| `Bool` | `uint8_t` | `Bool` | `UInt8` | 8 |
| `USize` | `size_t` | `USize` | `USize` | 64 (§2.4) |

Milestone 5c adds the rows of §10.1 (signed integers, `ISize`, `Char`, enumerations,
single-field structures and erased `Prop` arguments), and `Float` to the float profile
(`docs/floats.md` §7).

- Arity at least 1. A nullary extern is declared as a C *variable* (`extern uint64_t S;`), not a
  function (`EmitC.lean:495-498`), so a call would read the routine's first bytes as data.
- At most 6 INTEGER arguments (`rdi, rsi, rdx, rcx, r8, r9`) and 0 SSE arguments in `int-v1`.
  Milestone 5 allows up to 8 SSE arguments, counted independently. Milestone 8a lets a
  `float-v1` routine take more of either, on the stack: the specification states
  `ImplementsFloat … (stackArgs := k)` with `k = (n − 6) + (m − 8)` for `n` INTEGER and `m` SSE
  arguments (truncated subtraction), at most `maxStackArgs = 16`, and the attribute and the reader
  require exactly that `k` (`docs/stack.md` §1, §6).
- The result is INTEGER, in `rax`.
- Non-polymorphic. The type is matched after `whnfR` (so reducible aliases are fine). Until
  milestone 5c, no dependent arrows; since then, a later parameter or the result may depend on an
  earlier parameter (through a `Prop` argument or a `Subtype`, §10.1).
- *As implemented (PR 1g):* `USize` is accepted, with the row above. The canonical instance
  builder uses the zero-extension instance of §2.4, of width 64. The C type is `size_t` in each
  check: in the manifest's expected prototype, in the prototype that the reader derives from the
  final signature (part 2, where `USize` is the final type), in the facet's check of the C file
  (part 3), and in the image check's check of every caller's prototype (§9.3). On LP64,
  `uint64_t` and `size_t` are compatible typedefs on the pinned toolchain. The checks compare
  prototype spelling, so a prototype written with `uint64_t` is rejected.
  Before any of these, the attribute requires `System.Platform.numBits = 64` (§2.4). (In PR 1e
  `USize` was still rejected as an unsupported type.)

**Expected lowered signature.** From the type alone (not from options), the attribute computes the
parameter list `(lean, c, borrow)`, where `borrow` is true exactly when the binder type is marked
`@&`, the result, and the C prototype text `"<cres> S(<c₁>, …, <cₙ>);"`. All of these go into the
manifest (§8.1).

**The checks.** The compiler lowers an extern declaration in `LCNF.toDecl`
(`Compiler/LCNF/ToDecl.lean:50-83`). It takes the extern path only when `getExternAttrData?`
succeeds. Otherwise it translates the body. It returns a *pure* declaration, with
`borrow := !compiler.ignoreBorrowAnnotation && isMarkedBorrowed type`. The final impure signature
exists only after compilation (`getImpureSignature?`, `LCNF/PhaseExt.lean:167-178`). Calling
`compileDecls` from inside the attribute does not work: the declaration is then compiled twice,
and the `.olean` writer panics (`getImpureDeclIndices … assertion violation`) [elaborated]. So:

1. **At elaboration (attribute), early diagnostic.** Inside `withoutModifyingEnv`, install the
   intended `@[extern "S"]` attribute on `foo`, then run `LCNF.toDecl foo` in `CompilerM`, with the
   options in scope at the declaration. Compare its parameters against the expected **pure**
   types (`Bool` stays `Bool` at this stage) and borrow flags. A mismatch is an error, located at
   the declaration. This catches
   `set_option compiler.ignoreBorrowAnnotation true in @[asm_extern s] def foo (x : @& UInt64) …`.
   `CompilerM.run` discards its own state, and `withoutModifyingEnv` restores the environment.
2. **At build time (reader), the final signature.** The reader (§8.2) reads
   `getImpureSignature? X` from the imported environment, typed, and compares the parameter
   types, the borrow bits and the result type with the manifest's expected signature, mapped to
   impure types (`Bool` becomes `UInt8`). [elaborated: for
   `def s1 (x : @& UInt64) (b : @& Bool) : UInt64`, the reader read
   `#[(UInt64, true), (UInt8, true)] → UInt64`; with `compiler.ignoreBorrowAnnotation` set, the
   borrow bits were `false`. So scalar `@&` parameters do get `borrow = true`.]
   *As implemented (PR 1e):* the reader first requires the manifest's borrow bits to be exactly
   those of `X`'s binders (`@&`, read from `X`'s type), so a hand-written manifest cannot record
   the observed final bits instead of the declared ones; then it compares the final signature with
   the manifest. Fixture 8b reaches the final comparison by skipping the attribute's early check
   (`asm_extern.testing.skipLoweringCheck`) under `compiler.ignoreBorrowAnnotation`. The reader
   also derives the C prototype from the final signature and the symbol (the C type of each
   final type), and requires the manifest's `cPrototype` to be that text; the facet's part 3
   compares the C file with the derived text, not with the manifest's.
3. **At build time (facet), the C text.** For an extern declaration with a `standard all` entry,
   `EmitC` writes exactly one prototype line `"<cres> S(<c₁>, …);"` (`isExternC` is true, so there
   is no `LEAN_EXPORT`; `ExternAttr.lean:124-127`, `EmitC.lean:456-512`). The facet requires that
   line to occur exactly once in the defining module's C, equal to the manifest's `cPrototype`.
   Elaborated output for a three-argument example:
   `uint32_t asm_extern_foo(uint64_t, uint8_t, uint8_t);`, for `UInt64 → Bool → UInt8 → UInt32`.

Final borrow bits have no ownership effect for unboxed scalars, but PLAN.md's criterion is the
*final* signature, and part 2 checks it now, at no extra cost. Callers in other modules use the
defining module's stored signature, so `compiler.ignoreBorrowAnnotation` at a call site has no
effect on the callee's lowering.

### 10.1 More scalar signatures (milestone 5c)

Lean's C backend passes more types than the six of the table as one C scalar. The compiler's
final (impure) type of a parameter comes from `toImpureType` (`LCNF/ToImpureType.lean`): a
structure with exactly one relevant field (`hasTrivialImpureStructure?`) is replaced by that
field, recursively; an inductive type whose constructors have no relevant fields is an
enumeration, `uint8_t`, `uint16_t` or `uint32_t` by the number of constructors
(`impureTypeForEnum`); and an erased parameter (a proof or a type) has the final type `◾`
(`lcErased`), and no C parameter (`paramsWithoutErased` in `emitFnDeclAux`). Each row below was
observed with probes compiled by the pinned toolchain's `lean -c`, and the fixtures of
`tests/AsmExternTests/Signatures.lean` check it in every build (below).

| Lean type | Kind | C type | Final type | Canonical instance | Value in the register |
|---|---|---|---|---|---|
| `Int8`, `Int16`, `Int32`, `Int64` | scalar | `uint8_t` … `uint64_t` | `UInt8` … `UInt64` | `instSysVScalarInt8` … (`IntN.toBitVec`) | the two's-complement bits |
| `ISize` | scalar | `size_t` | `USize` | `instSysVScalarISize` (`toInt64.toBitVec`, width 64) | the bits; the sign extension to 64 bits at either width, as for `USize` (§2.4) |
| `Char` | scalar | `uint32_t` | `UInt32` | `instSysVScalarChar` (`val.toBitVec`) | the scalar value |
| an enumeration `E`: no parameters or indices, not recursive, at least two constructors, each with only proof fields | `enum` | `uint8_t` (< 2^8 constructors), `uint16_t`, `uint32_t` | `UInt8`, `UInt16`, `UInt32` | `SysVScalar.enum E w E.ctorIdx` | the constructor index |
| a structure `S` with one relevant field `f : T`, `T` an integer type of this section or §10 | `struct` | `T`'s | `T`'s | `SysVScalar.ofField (S.f params)` over `T`'s instance | the field |
| a proposition `P` (an argument) | `erased` | none | `◾` | `instSysVFnProp` (no register) | — |

`Ordering` and `Subtype` have library instances; any other enumeration or structure needs an
instance written out (`instance : SysVScalar E := .enum E 8 E.ctorIdx`), which the attribute
compares with the canonical one, as for every instance (§12 check 5).

**Statement.** `Implements` is unchanged. Two `SysVFn` instances are new (and their `SysVFnF`
counterparts, `docs/floats.md` §2.2):

```lean
instance (priority := low) instSysVFnPi {α : Type} {β : α → Type} [SysVScalar α]
    [∀ x, SysVFn (β x)] : SysVFn ((x : α) → β x)      -- as instSysVFnArg
instance instSysVFnProp {P : Prop} {β : P → Type} [∀ h, SysVFn (β h)] :
    SysVFn ((h : P) → β h) :=
  ⟨fun f args r => ∀ h : P, SysVFn.Spec (f h) args r⟩
```

`instSysVFnPi` is used for an argument on which the rest of the type depends, `instSysVFnArg`
otherwise. A `Prop` argument consumes no register, and the spec holds under every proof of it.
The proof is available only in the postcondition: `CallSpec`'s precondition is unchanged, so the
routine must still return, without faulting, from every entry state, whatever the argument
registers hold. A `Prop` argument can therefore not be used to rule out a fault (`div` by zero),
and the property of S§7 that an admitted routine cannot fault on any register value is kept.

**Classification.** `AsmExtern.Classify.classify` replaces the attribute's scalar matcher. It
walks the declaration's type with `whnfR`, classifies each binder and the result, and builds the
canonical type and instance of each; `Manifest.canonFn` assembles the function type and the
`SysVFn` (or `SysVFnF`) instance. For a signature of §10's types it builds exactly the previous
`fnType` and `fnInst`, so existing certificate types are unchanged. It refuses, with the reason in
the message: one-constructor types without relevant fields (`Unit`: a boxed `lean_object*`);
monadic types (`IO`, `BaseIO`, `EIO`, `ST`, `EST`, and any `m α` with a `Monad m` that is not an
inductive type), checked before `whnfR` unfolds them to function types; function types (closures),
`Thunk` and `Task` (they need calls into the runtime); type arguments other than `(α : Type)`
(§10.3); structures over `Float32` or `Float`; a declaration whose only arguments are erased
(its C function has no parameters, so it is nullary for §10's arity rule); and every other type,
which Lean passes as an object.

Two names in the canonical instances come from metadata that a user can change, and both are
checked rather than trusted. `E.ctorIdx` can be written by hand when `genCtorIdx` is off, so
`checkCtorIdx` requires it to have type `E → Nat` and to be definitionally the compiler's index
(`ConstructorVal.cidx`) on each constructor, applied to proofs of its fields. Since every value of
`E` is a constructor, this fixes the function. The projection named by the structure's metadata can
be registered as any function, so `checkProjFn` requires its value to be `fun ps s => s.i`
(`Expr.proj` of the field the compiler passes). `tests/AsmExternTests/Errors.lean` has one
rejected case of each.

**Manifest.** Version 2. Each parameter and the result records its `kind` (`scalar`, `enum`,
`struct`, `erased`), the name of the enumeration or structure type, the scalar row it is passed
as (`lean`) and its C type (`""` for an erased parameter). The expected C prototype omits erased
parameters. Version 1 manifests are rejected. Version 3 (milestone 8) adds the kind `object`
(§10.2); manifests of earlier versions are rejected.

**Reader.** The reader classifies `X`'s type with the same code, in the imported environment, and
requires the manifest's signature to be the result. The certificate's expected type is built from
that classification (`certifiedTypeOf`), not from the manifest; it is under the premise
`System.Platform.numBits = 64` exactly when the classified signature has `USize` or `ISize` (§2.4). The final-signature comparison
expects `lcErased` at an erased position, and the derived C prototype drops those positions. So the
attribute's classification is checked against the compiler's own lowering in every build: an
enumeration or structure that the compiler did not lower to the expected scalar fails the build.

**Early check (part 1).** The pure LCNF types of `toDecl` are compared by kind: the type itself
for a scalar or an enumeration, the structure's name at the head for a structure, `lcErased` for a
proof.

**Fixtures.** `tests/AsmExternTests/Signatures.lean` proves one routine for each row with
`asm_vcgen`: a user enumeration and `Ordering`, a `Prop` argument, a structure, `Subtype` as
argument and result, `Int8`, `Int16`, `Int32`, `Int64`, `ISize` and `Char`. Each is object-checked
and image-checked, and the reader checks its final signature. `Main` calls each from compiled Lean
(every constructor of the enumerations, signed edge values), and `tests/signatures/run.sh` calls
each from C, after checking that its declarations are exactly the prototypes in the module's
generated C. `tests/AsmExternTests/Errors.lean` has one rejection per refused kind.

### 10.2 Borrowed objects (milestone 8)

A borrowed (`@&`) argument of a type of `Manifest.objectTypes` (`ByteArray`, `FloatArray`,
`String`, and `Array T` for `T` one of `UInt8`, `UInt32`, `UInt64` and `Float`) is a `lean_object*`, an INTEGER argument, in the float profile only. Owned object arguments and object
results are refused. The model, the statement (`SysVFnF.Pre`, `WithPre`), the manifest's kind
`object` (version 3), the lowering and prototype checks and the fixtures are in
`docs/objects.md`.

### 10.3 Type arguments (milestone 9) [elaborated, proved]

An argument `(α : Type)` is erased by Lean's C backend: the final signature has `◾` there and the
C prototype has no parameter for it, as for a `Prop` argument [observed, `v4.37.0-rc2`, for
`@[extern]` declarations]. The spec holds at every type:

```lean
instance instSysVFnType {β : Type → Sort u} [∀ α, SysVFn (β α)] :
    SysVFn ((α : Type) → β α) :=
  ⟨fun f args r => ∀ α : Type, SysVFn.Spec (f α) args r⟩
```

and `instSysVFnFType` for the float profile, whose precondition `SysVFnF.Pre` is also taken at
every type. A function type with a type argument is in `Type 1`, so `SysVFn`, `SysVFnF`,
`Implements`, `ImplementsFloat`, `Certified`, `CertifiedFloat` and the theorems about them
(non-vacuity, the first-return and locality theorems) take `{α : Sort u}`, and the instances for
an argument (`instSysVFnArg`, `…Pi`, `…Prop` and their float counterparts) take the rest of the
type in `Sort u`. The statements are otherwise unchanged. The certificate is
`Certified.{l} α inst lit elit foo n` with `l` the universe of the canonical function type
(`Signature.fnLevel`): `1` without a type argument, so existing certificates differ only by that
explicit level, and `2` with one. The attribute applies the certificate's constants at `l`, and the
reader rebuilds the type at the `l` of its own classification.

Only `(α : Type)` is supported: a binder in another universe (`Type 1`) or a type former
(`Type → Type`) is refused with the reason, and a universe-polymorphic declaration is refused as
before. A later type may mention the type argument, for example a structure `Handle α` with one
`UInt64` field; its instance is then a `Pi` instance over the type argument.

The manifest, version 4, records a type argument with the kind `type` (no `lean` or `c` type).
The early lowering check expects the pure LCNF type `Type` at its position, and the final-signature
comparison `lcErased`, as for a `Prop` argument. `asm_vcgen` introduces a type argument as it does a
`Prop` argument. The fixtures (`tests/AsmExternTests/TypeArgs.lean`) have a type argument first,
between two integer arguments, in front of a structure over it, and in the float profile through
`asm_extern def`; `Main` calls each, `tests/AsmExternTests/Manifest.lean` checks the manifest's
kinds and C prototype and that the certificate is at universe `2`, and
`tests/AsmExternTests/Errors.lean` has the refusals.

---

## 11. Facet hardening and `include_asm`

**Facet order.** For a library:
1. Check the supported configuration (§3.4) **first**, before reading anything, and fail on
   anything else: "asm_extern: target `T` is not supported (x86-64 Linux LP64 SysV, C backend
   only)". *As implemented (PR 1e):* "first" means before the reader runs and before anything is
   assembled; the facet's dependencies (the modules' elaboration, the reader executable) are built
   before it.
2. Fetch the exact `.olean` parts (§8.2) and run the reader: manifests, certificates, the
   correspondence, proof-policy and prototype checks (§8.3), the final signatures (§10, part 2),
   the inventory and the expected-object records.
3. For each routine: check `inputs` (below), write `S.s` from `source`, assemble (§9.1), run the
   object check on the certified literal (§9.2), which writes the evidence, and check the C
   prototype (§10, part 3).
4. `ld -r -o asm_extern.o S₁.o …`, recording which member carries each `.text.S`. A module with no
   routines produces an empty object with only `.note.GNU-stack` and the SHSTK note (§9.5).
5. Record the inventory, expected-object records, evidence and member records as outputs.
   *As implemented (PR 1e):* these records are sidecar files in the facets' directories, not Lake
   outputs. Lake receives only the path each facet returns (the inventory for `asm_extern.read`,
   the aggregate for `asm_extern.o`) and the trace set with it. The facets regenerate every
   sidecar on each build (the reader writes the inventory and the module records; the object
   facet the evidence, the member record and the aggregate) and validate each one they read back
   (a module's records against their digest and identity in the inventory, each member against
   the digest in its evidence).

**Trace.** The facet's trace includes:
- the hashes of every `.olean` part read, and of the module's C file;
- the configuration of §3.4: backend, `leancArgs`, `moreLeancArgs`, `weakLeancArgs`,
  `LEAN_CC`, the C compiler's `-dumpmachine`;
- the absolute paths and `--version` output of `as`, `ld`, `llvm-objdump` and `llvm-readobj`,
  and the exact flags;
- the emitter version, and the hashes of the `asm_extern_read` and `asm_extern_objcheck`
  executables;
- the current contents of every recorded `include_asm` input (below).

Changing any of them rebuilds the object.

*As implemented (PR 1e).* Neither facet has an up-to-date check: both run on every build (§1.1),
so every item above is checked again each time rather than compared through a trace. The traces
matter only to Lake's consumers of the facets (the link of an executable): the read facet's trace
is the inventory's content, and the object facet's is the aggregate's SHA-256, the records'
SHA-256 and the configuration (with the tool paths and versions). The checker executables are
those of the `asm_extern` package (`Package.findLeanExe?`), not the first target of that name
in the workspace, which would be the root package's. The package itself is identified by its
directory (the lakefile's `__dir__`), not by name, and the facets reject a workspace with another
package of the same name: Lake resolves `findPackageByName? asm_extern` to a root package that
is itself named `asm_extern` (fixture `tests/samename`; Lake loads both packages only when it
resolves the dependencies afresh). That guards against a mistake (a root target
named like a checker, fixture in `tests/downstream`); a substituted checker binary in `.lake`, an
alias that rebinds `asm_extern`, or a replaced facet is out of scope (§1.1).

**A library without the facet.** A library whose modules have routines but whose native facets
omit `asm_extern.o` gets no facet run at all, so the routines' symbols would be undefined at the
link. Nothing in such a library's build is this package's code, but its modules import
`AsmExtern.Attr`, whose library's native facets are this package's. These are
`asm_extern.facetcheck` and `asm_extern.facetcheck.export`, which return the object of Lake's
`Module.oFacet` and `Module.oExportFacet` (the defaults: the same job and path), and which are not
memoized. When one is fetched for `AsmExtern.Attr` directly by the `linkInfoExport` or
`linkInfoNoExport` facet of a module `R` (the innermost keys of Lake's call stack), it first checks
`R` and every module `R` imports: each one that imports `AsmExtern.Attr`, has no `moreLinkObjs`,
and whose library's native facets omit `asm_extern.o`, must have no routine (an `X._asm_manifest`
in its `.olean` parts, read together with `readModuleDataParts`) that the C file of another linked
module calls. The defining module's own C always refers to the symbol, from the `___boxed` wrapper,
which the linker discards when nothing uses it: the manual elaborates routines in a library without
the facet and its executable links. A routine called only from its own module is therefore not
diagnosed, and its link fails with the linker's undefined symbol as before. Otherwise the job fails before
the link runs: "asm_extern: `M` has `@[asm_extern]` routines, but the library `L` (package `P`)
does not build them: its `nativeFacets` do not include the facet `asm_extern.o`, so the executable
`E` would not link (`S` is undefined). Add to lakefile.lean, …", followed by the `module_data` line
and the `nativeFacets` field for `L`. This is a diagnosis, not a check: it can only fail a build,
and the image check classifies the two facets as the C objects they return (§9.3), recompiles
them, and still rejects a routine whose aggregate is not linked. A library with `moreLinkObjs` is
not diagnosed, since its objects may define the symbols; the image check rejects such inputs.

**`include_asm`.**
- It no longer calls `stripDirectives`. It parses the file with an explicit directive table
  (*as implemented in PR 1e, tighter in these points:* a statement separator `;` is an error on any
  line; a directive on the same line as a label is an error; `.text` takes no subsection;
  `.globl`/`.global` name exactly one symbol, the entry; `.size` has exactly two operands; `.cfi_*`
  is dropped only inside the routine, and after `.size` only `.cfi_endproc` (which compilers emit
  there), `.ident` and the stack note may appear):
  - **dropped, outside the routine only** (before the entry label): `.text`, `.globl S`,
    `.type S,@function`, `.p2align`/`.align`/`.balign` (the emitter sets the alignment), `.file`,
    `.ident`, `.section .note.GNU-stack…`;
  - **dropped anywhere**: `.cfi_*` (we emit no unwind tables), and `.size S, …` at the end;
  - **an error anywhere else**: any alignment directive after the entry label, data directives
    (`.byte`, `.long`, `.quad`, … until milestone 5), `.section` other than the above, `.org`,
    `.fill`, `.skip`, `.set`, `.equ`, macros, and every directive not in the table.
- *As implemented (PR 1e, `AsmExtern/Include.lean`):* tabs are read as spaces (Kraken's parser
  does not accept them), and each dropped line becomes an empty comment, so line numbers in
  Kraken's errors still match the file. `.globl`, `.global` and `.type` must name the entry label;
  `.size S, …` (also only for the entry) ends the routine. Errors have the form
  "include_asm: `<line>` at FILE:N: <reason>".
- **Provenance.** *As implemented (PR 1e):* `include_asm "f.s"` elaborates to
  `AsmExtern.includedAsm input lit`, where `includedAsm` is the identity and `input` is the
  JSON record of the file (module, path, SHA-256). The record is part of the term, so it survives
  in a definition's value, directly in a spec's statement (`Implements (include_asm "f.s") …`), in
  an entry computed from a file, and when no declaration is being elaborated. `inputsIn` collects
  the records in the spec's statement and, transitively, in the values of the definitions it uses
  (outside `Init`, `Std`, `Lean` and `Kraken`). The attribute records them as `inputs`; the reader
  requires the manifest's spec to be used by the certificate's proof and recomputes the inputs from
  it, so a manifest that omits one is rejected. A program computed at elaboration time by
  evaluating such a term (so that the term itself is not kept), or a file read by other means
  (Kraken's `include_x64`, a custom elaborator), leaves no record. That is a staleness gap, not a
  soundness one: the object comes from the certified literal.
- Files may end in `.s` or `.S` (the repository's own test uses `Max.S`). There is no
  preprocessor either way.
- The manifest's `inputs` records the owning module, the path relative to that module's source
  file (§8.1, as implemented), and the SHA-256 of the bytes actually parsed (see *Provenance*).
- **Tracking.** Lean records no file dependencies that Lake could see, and there is no built-in
  per-including-module external-file dependency in rc2's module setup path. Library `needs` is
  mixed into each module's setup trace (`Build/Module.lean:665-668, 715-728`), so the supported
  setup is:

  ```lean
  input_dir asm_sources where path := "MyLib"; filter := .extension (.mem #["s", "S"])
  lean_lib MyLib where
    needs := #[asm_sources]
    nativeFacets := …
  ```

  Editing a `.s` file then rebuilds the library's modules. That is coarse, but correct (Q8). The
  README's manual section documents this setup; Q8 itself, per-module tracking, is not solved.
- **Guard.** *(As implemented in PR 1e, the guard simply runs on every build, before anything is
  assembled; the rest of this item describes the design with an up-to-date check.)* The facet's
  object job is built with `buildFileAfterDep … (extraDepTrace := …)`, and
  the extra trace is the hash of the *current* contents of every recorded input. Lake computes
  `extraDepTrace` before deciding whether the existing object is up to date
  (`Build/Common.lean:779-786`), so the guard runs on a cache hit too. The comparison with the
  recorded digest happens inside that `extraDepTrace` action itself, before the cache decision.
  If an input's current hash differs from the manifest's, the action fails with: "asm_extern: `MyLib/double.s` changed since `MyLib.Double` was
  elaborated (sha256 a1b2… recorded, now c3d4…). Add the directory to the library's `needs`
  (see the manual)." A stale `.olean` is never linked silently. It would also be *sound* to link
  it, since the object comes from the certified literal, but the edit would be ignored.

---

## 12. The attribute, in order

`@[asm_extern spec] def foo := P`, at `afterTypeChecking`, `global` only:

1. `spec` exists, has no universe parameters, and its type is a proposition of the form
   `AsmExtern.Implements prog entry f stack` (after `instantiateMVars`, `consumeMData`).
   `ImplementsWith` is rejected. Its original kind is not an axiom (`getOriginalConstKind?`, since
   imported theorems in the module system are exported as axioms; `AddDecl.lean:128-131`).
2. `stack` is a raw literal or `@OfNat.ofNat Nat n (instOfNatNat n)` (§2.1), and `≤ 128`.
3. `debug.skipKernelTC` is not set (§5.1).
4. Axioms: `collectAxioms spec ⊆ {propext, Classical.choice, Quot.sound}`. Anything else is an
   **error**, naming the axiom, with a hint for `sorryAx`, `Lean.ofReduceBool`/`Lean.trustCompiler`
   and the `…_native.native_decide.ax_…` auxiliary axioms. (The certificate is audited again in
   step 10.)
5. **The prototype.** `foo` is a non-universe-polymorphic definition whose value, after
   eta-reduction, is a constant `P` of the same type: the identified executable prototype,
   recorded in the manifest. Its type is supported (§10), arity 1–6, with no SSE arguments in
   `int-v1`. `α` is defeq to `foo`'s type. `inst` is defeq to the canonical instance built from
   the type (instance search is not trusted). `f` is defeq to `foo` at `.all` transparency.
   The logical reference, the one the certificate is about, is `foo` (and so `P`, by delta). The
   executable reference, the one the difftest runs, is the compiled `P`.
6. **Overrides (hygiene, not part of the guarantee).** *(Implemented in PR 1f; skipped under
   `asm_extern.testing.skipPrototypeOverrideCheck`, for fixture 4e.)* No `@[implemented_by]`,
   `@[extern]` or
   `@[export]` on `foo` or `P`, and no `@[csimp]` lemma, visible at the declaration, whose
   left-hand side is `foo` or `P`. Lean permits these replacements without an equivalence proof
   (`Compiler/ImplementedByAttr.lean:40-43`), and the compiler rewrites call sites with them
   (`LCNF/Simp/SimpValue.lean:55-64`, `Compiler/CSimpAttr.lean:116`). A module compiled later can
   still add one; that, like all of Lean's compiler substitutions, is trusted Lean behaviour (§1,
   §14). The early override walk of §5.1 also runs over `P`'s compiled dependency closure (outside
   `Init`, `Std`, `Lean`), and reports what it finds. The difftest additionally checks, as PLAN.md
   requires, that its call to `P` does not resolve to `S`.
7. The freeze (§5): evaluation, reification, budget, `foo._asm_frozen`.
8. The subset (§6): `IntProfile.admits` in compiled code first, for a located error, then
   `foo._asm_subset` in the kernel.
9. The layout (§4), then the certificate `foo._asm_verified` (§5.1, step 6). All with forced
   kernel checking.
10. `collectAxioms foo._asm_verified ⊆ {propext, Classical.choice, Quot.sound}`.
11. Signature (§10, part 1).
12. Unreify, emit, write the manifest (§8), and set `@[extern "asm_extern_<foo.mangle>"]`.

Every generated declaration has an internal name (`_asm_…`), and is either a theorem or a
`noncomputable def` (`foo._asm_layout`, `foo._asm_manifest`) that compiled code never references.
In the scratch project, a `def` added by `addDecl` without compilation, and then used from compiled
code, failed the rc2 IR check ("unknown join point") with a panic in `ExplicitBoxing`.

---

## 13. Milestone-1 regression fixtures

Every fixture is a `#guard_msgs` test in `tests/` unless marked *(build)*, which means a Lake
fixture driven by a CI script. The messages are the intended final wording. The milestone-2
error-message pass may polish it, but must keep each fixture's meaning. Attribute fixtures start
from a clean `Implements` proof, so each reaches the check it is about. The freeze's own unit
tests are in §5.6.

| # | PLAN item | Fixture | Expected |
|---|---|---|---|
| 1a | impossible stack reservation | `theorem s : ImplementsWith (2^64) p "f" f` (provable vacuously; the fixture proves it, by unsatisfiability of `Call`), then `@[asm_extern s]` | `asm_extern: `s` must state `AsmExtern.Implements prog entry f (stack := d)`, but its type is …ImplementsWith…` |
| 1b | | `Implements.intro (stack := 200) …` | `decide` failure: `200 ≤ maxStack` is false |
| 1c | | `Implements (stack := n) …` with `def n := 64` | `asm_extern: the stack budget in `s` must be a numeral, but it is `n`` |
| 1d | | a local `instance : OfNat Nat 64 := ⟨0⟩` in scope at the spec | `asm_extern: the stack budget in `s` must be a numeral …` (non-canonical instance) |
| 2a | a program with no layout | duplicate label, spec proved vacuously by `absurd L.unique_labels` | `asm_extern: the program has no well-formed layout: label `a` is defined more than once` |
| 2b | | `jmp memcpy` with no `memcpy:` label | `asm_extern: the program refers to label `memcpy`, which it does not define` |
| 3a | alignment directive inside a routine | `⸨prog| f: … .align 16 … ret⸩` (Kraken's inline syntax accepts `.align`, not `.p2align`; it parses to `nopalign`) | `asm_extern: alignment directives are not allowed inside a routine (directive 3, `.align 16`): GNU as may emit any number of padding bytes for them` |
| 3b | | `include_asm` file with `.p2align 4` after the entry label | `include_asm: `.p2align 4` at f.s:5: alignment directives are only allowed before the entry label` |
| 3c | | `.p2align 4` before the entry label (clang style) | accepted. The emitted object has no padding (object check) |
| 4a | an override that changes the evaluated program | `@[implemented_by evil] def prog := good`, clean spec about `good` | `asm_extern: the program in `s` depends on `prog`, whose compiled code may differ from its definition (`@[implemented_by evil]`)` |
| 4b | | 4a with `set_option asm_extern.testing.skipOverrideCheck true` | `asm_extern: the kernel rejected `prog = <literal>`: compiled evaluation of the program disagrees with its definition` |
| 4c | | an `@[extern]` helper in `prog`'s computation, early check disabled | as 4b |
| 4d | an override on the reference (hygiene) | `@[implemented_by Q] def P …`, or a `@[csimp]` lemma `P = Q` in scope | `asm_extern: the prototype `P` has a compiler override (`@[implemented_by Q]`); the difftest would run `Q`, not `P`` |
| 4e | | *(build)* `@[implemented_by Q] def P` with `Q` deliberately computing a different value, check disabled; the difftest calls `P` natively | the difftest reports a value mismatch between `S` and the compiled prototype. (A `@[csimp]` lemma proved by `rfl` cannot be detected by values, and is outside the guarantee, §1) |
| 5 | a computed program | built by structural recursion | accepted. `#check foo._asm_verified` prints the canonical literal |
| 6 | an opaque program | the freeze unit tests of §5.6 (an `opaque` or `partial` program has no independently provable clean spec, so an attribute fixture could not reach the freeze) | as §5.6 |
| 7 | a nullary extern | `@[asm_extern s] def c : UInt64 := c_prototype` | `asm_extern: `c` takes no arguments. Nullary functions are not supported: Lean's C backend declares a nullary extern as a variable, not a function.` |
| 8a | lowered-signature mismatch, `compiler.ignoreBorrowAnnotation` | `set_option compiler.ignoreBorrowAnnotation true in @[asm_extern s] def foo (x : @& UInt64) …` | `asm_extern: the compiler will pass parameter `x` of `foo` as owned (`compiler.ignoreBorrowAnnotation` is set), but its type marks it borrowed (`@&`)` |
| 8b | lowered-signature mismatch, final | *(build)* `set_option asm_extern.testing.perturbSignature true` records a wrong expected signature | reader: `asm_extern: the final signature of `foo` is `(UInt64, borrowed) → UInt64`, but the manifest expects …` |
| 8c | | *(build)* `set_option asm_extern.testing.perturbPrototype true` records a wrong `cPrototype` | facet: `asm_extern: the C prototype of `asm_extern_foo` in Foo.c is `uint32_t asm_extern_foo(uint64_t, uint8_t, uint8_t);`, but the manifest expects `…`` |
| 9a | a `.s`-only edit on an incremental build | *(build)* with `needs`: build, run, edit only `f.s` (a different instruction sequence, its proof of the same prototype still holds), rebuild, run | the module is re-elaborated; the certified literal and the object bytes change; the executable's output is the **same** (both versions compute the prototype) |
| 9b | | *(build)* without `needs`: the same edit | facet, on the cache hit: `asm_extern: `f.s` changed since `M` was elaborated (sha256 … recorded, now …). Add the directory to the library's `needs` (see the manual).` |

*As implemented (PR 1e).* 7 (with a correct nullary spec, so that only the arity check rejects
it) and 8a are in `tests/AsmExternTests/Errors.lean`; 3b, 3c, the tightened directive table and
the provenance cases in `tests/AsmExternTests/Include.lean`; the aggregate check's negatives in
`tests/objcheck/cli.sh`; 8b, 8c, 9a and 9b, and the correspondence, reader, object-check,
configuration and state-substitution rows, in `tests/reader-fixture` (`run.sh`, run by CI); the
private declaration and the same-named executables in `tests/downstream`. In 9a the edited file is
in a library with `needs`, and in 9b in a second library without; 9b and the emitter fault first
reach a warm build in which the module is not elaborated again. Beyond the rows below, the reader
fixture has an isolated negative for each set relation (`DropManifest`, `DropExtern`,
`ManifestOnly`), each manifest field (`ManifestDecl`, `ManifestModule`, `ManifestCertificate`,
`ManifestSymbol`), the extern entry's shape (`ExternBackend`), a non-theorem certificate
(`NonTheorem`), a non-canonical entry (`NonCanonical`), an exported name (`ExportPrefix`), an
inline entry (`InlinePrefix`), forbidden inline patterns (`InlineDigraph`, the red team's
digraph and `_Pragma("redefine_extname …")` pattern, and `InlineHash`, `InlineTrigraph`,
`InlineSplice`, `InlineNewline`, `InlinePragma`, `InlineAsm`; and, for the expression grammar of PR 1f, the red team's `weakref` pattern `InlineStatement`, `InlineSemicolon`, `InlineString`, `InlineAttribute` and `InlineParen`), an export entry added by hand whose name is not an identifier (`ExportRaw`), an imported module of a library
without the facet with a reserved extern symbol of another signature (`ClosureExtern`) or a
forbidden inline pattern (`ClosureInline`), omitted inputs (`DropInputs`), declared borrow bits
(`PerturbSignature`), the final signature's borrow bits (`Lowering`, 8b), parameter type
(`FinalParam`) and result type (`FinalResult`), the last two by replacing the compiler's final
signature from source, the derived C prototype (`PerturbPrototype`, 8c, now caught by the reader), the C file's
prototype line changed, missing and duplicated (a substituted C file with its Lake hash updated),
substituted records, aggregate, evidence, `.olean` part and C file, a wrong set of parts, a
missing dependency, `weakLinkArgs`, the probe (`-m32`), package- and executable-level options,
`CCC_OVERRIDE_OPTIONS`, `bootstrap := true` (`Bootstrap`), a sibling library's `-D`
(`SiblingFlag`), a root package named `asm_extern` (`tests/samename`), and a non-GNU `as` and `ld` and
non-15 `llvm-objdump` and `llvm-readobj` on a warm build. The substitution rows model stale or
partial state; under §1.1 hand-written files in `.lake` are out of scope, and those checks are
defence in depth. Wording that
differs from the tables: the reserved-prefix message, shared by the drop-certificate row, is "`X`
is registered as `S`, which uses the reserved prefix `asm_extern_`, but has no certificate"; the
object check says "the literal has" (PR 1d's wording), and the emitter fault adds 1 to the first
immediate; configuration errors name the package, library or executable that has the option;
`LEAN_CC` is reported as "the environment variables `LEAN_CC` must be unset"; the `weakLeancArgs`
fixture uses `-fno-builtin` (§3.4).

The other milestone-1 checks get fixtures too (PLAN.md: "`#guard_msgs` covers every attribute
check"):

| Check | Fixture | Expected |
|---|---|---|
| hard axiom error | a clean spec that uses a small decidable lemma proved by `native_decide` | `asm_extern: `s` depends on the axiom `lemma._native.native_decide.ax_1_1`. Specs may use only `propext`, `Classical.choice` and `Quot.sound` (no `native_decide` or `bv_decide`).` |
| | spec with `sorry` | `asm_extern: `s` depends on `sorry`` |
| | spec is an axiom | `asm_extern: `s` is an axiom` |
| kernel checking | `set_option debug.skipKernelTC true in @[asm_extern s] …` | `asm_extern: kernel checking is disabled (`debug.skipKernelTC`)` |
| | *(build)* a complete, correctly typed triple (extern registration, manifest, certificate with the reconstructed type) written by hand, whose certificate's proof uses `sorry` or a user axiom | reader, before assembly: `asm_extern: the certificate `foo._asm_verified` depends on the axiom `sorryAx`` |
| | *(build)* a module that adds `s` with kernel checking skipped (a false `Implements` proof), then a clean `@[asm_extern s]` in another module | the attribute accepts (it cannot tell). `lake run asm_extern_replay` fails: `(kernel) declaration type mismatch` in the closure of `foo._asm_verified` |
| instances | a bogus `SysVFn` instance, with a clean spec proof | `asm_extern: the SysVFn instance in `s` is not the canonical one for `UInt64 → UInt64`` |
| subset | memory operand (`movq (%rdi), %rax`) | `asm_extern: directive 1 (`movq (%rdi), %rax`) is outside the integer profile: memory operands are not allowed (the only memory access is the final `ret`)` |
| | `push`, `pop`, `call`, indirect `jmp`, `movs`, `stos`, `prefetch`, `xchg`, `btc` | the same form, with reasons from §6.2 |
| | write to `rsp` (`addq $8, %rsp`) | `…: `rsp` may not be written` |
| | `shlq $64, %rax` (masked count 0) | `…: shift count 64 is 0 after masking`. (`shll %cl, %eax` was rejected until PR 2c settled Q16; it is now an accepted fixture, with every other 32-bit `%cl` form) |
| | `popcnt`, `tzcnt`, `lzcnt`, BMI2, ADX | `…: `popcnt` is not in the x86-64-v1 baseline` |
| | `bsf`/`bsr` | `…: `bsf` is not supported (its result for a zero input is undefined in the SDM, but defined in Kraken)` |
| | any `Instr.avx` | `…: vector instructions are not in the integer profile` |
| | entry label not first | `asm_extern: the entry label `f` must be the first directive of the program` |
| | last instruction not `ret` | `asm_extern: the program must end in `ret`` |
| | jump to a trailing label | `asm_extern: label `.Lend` follows the last instruction, so jumping to it falls off the end of the routine` |
| | `byteArray`/`word` | `asm_extern: data directives are not supported in the integer profile` |
| | high-byte register | `…: `%ah`, `%bh`, `%ch` and `%dh` are not supported` |
| | immediate out of range (`addb $300, %al`) | `…: immediate 300 does not fit in 8 bits` |
| types | 7 arguments | `asm_extern: `foo` takes 7 integer arguments; at most 6 are passed in registers` |
| | `USize` argument and result with bit 63 set *(build)* | the call returns the expected value. *(As implemented, PR 1g: `tests/AsmExternTests/USizeRoutines.lean` proves `Implements` for `usizeXor : USize → USize → USize`, `usizeToUInt64 : USize → UInt64` and `usizeZero : UInt64 → USize`. `asm_extern_demo` calls them with bit 63 set, and CI runs the image-checked copy. `tests/usize/imagecheck.sh` checks that all three are retained routines of the checked image, and that a caller that declares one over `uint64_t` is rejected. `tests/reader-fixture` has the `size_t` probe cases (`ProbeSizeT`, and `ProbeTypedef`, which only an assertion on `size_t` itself catches), the `numBits` and `LAKE_OVERRIDE_LEAN` cases, and the C-prototype case. `tests/AsmExternTests/Errors.lean` checks the attribute's refusal on a simulated 32-bit platform, for `USize` in arguments and result, in arguments only (`usizeToUInt64`) and in the result only (`usizeZero`))* |
| correspondence | *(build)* `asm_extern.testing.jointFault`: the attribute changes one operand in both the manifest's `program` and `source` | reader: `asm_extern: the certificate type of `foo` does not match its manifest (directive 2)`. The source-only fault is the object-check row below |
| | *(build)* a manifest whose `prototype` is not `foo`'s value | reader: `asm_extern: `foo` is defined as `P'`, but its manifest records the prototype `P`` |
| | *(build)* a module where `asm_extern.testing.dropCertificate` omits both `_asm_verified` and `_asm_manifest` but keeps the extern | reader: `asm_extern: `foo` is registered as `asm_extern_foo` but has no certificate` |
| | a hand-written `@[extern "asm_extern_x"]` | reader: `… uses the reserved prefix `asm_extern_` but has no certificate` |
| reader | *(build)* a private attributed declaration | accepted; its certificate and manifest are found in the private part |
| | *(build)* a cache restore missing the module's `.olean.private` | the build fails, naming the module and the missing part |
| object check | *(build)* `set_option asm_extern.testing.emitterFault true` (the emitter prints `addq $-4` for `$-5`) | `asm_extern: object check failed for `asm_extern_foo`: instruction 2 decodes as `addq $-4, %rax`, but the certificate has `addq $-5, %rax`` |
| | *(build)* `addb $255, %al` and `addb $-1, %al`; `movl $-1` and `movl $4294967295`; `shlq $1` | accepted (effective-bits comparison) |
| image check | *(build)* a linked executable whose routine bytes are patched after linking | `imagecheck: bytes of `asm_extern_foo` differ from the checked object at offset k` |
| | *(build)* a relocation whose write span starts before `S` and overlaps it (constructed ELF) | `imagecheck: the loader writes [S − 4, S + 4) …` |
| | *(build)* link with `-z pack-relative-relocs` | `imagecheck: DT_RELR relocations are not supported` |
| | *(build)* wrong binding: a second object defining `asm_extern_foo` linked ahead of the facet object | `imagecheck: `asm_extern_foo` comes from `other.o`, not from the checked object` (or the linker's duplicate-definition error) |
| | *(build)* an image linked with `-s` (stripped) | `imagecheck: `app` has no symbol table and cannot be image-checked` |
| | *(build)* a constructed ELF with an `R_X86_64_COPY` relocation, and one with overlapping `PT_LOAD` ranges over `S` | `imagecheck: relocation type R_X86_64_COPY is not supported` / `… is mapped by more than one segment` |
| | *(build)* a static executable | accepted, with `S` `GLOBAL HIDDEN`. *(As implemented: a `-no-pie` `ET_EXEC`, in which LLD makes `S` `LOCAL HIDDEN`; §9.4)* |
| | *(build, PR 1f)* a reference from an object that is not a checked caller; a caller C file whose prototype is not the reader's | `imagecheck: `file` references `asm_extern_foo`, but it is not a checked caller object` / `imagecheck: the C file … declares `…`, but the reader's prototype is …` |
| | *(build, PR 1f)* constructed ELFs: `DF_TEXTREL`; `DT_PLTREL` = `DT_REL`; `DT_RELAENT` = 16; the routine's segment file-backed only up to `S`; a `.dynsym` entry defining `S` that no relocation names; one leaving `S` undefined; a second `.symtab` definition of `S` | `DT_TEXTREL is not supported` / `DT_PLTREL is not DT_RELA` / `DT_RELAENT is not 24` / `… is not inside the file-backed part of exactly one PT_LOAD segment` / `` `.dynsym` of `X` has an entry for `S` `` / `` `X` references `S` from another component … `` / `` `.symtab` of `X` has 2 definitions of `S`, not one `` |
| | *(build, PR 1f)* a linker trace without the definition of `S`; a caller C file that does not mention a routine its object references; one that uses it without the prototype | `the linker's symbol trace has 0 definitions of `S`` / `` `f` references `S`, but its C file `c` does not declare it `` / `` … uses `S` without its prototype `` |
| | *(build, PR 1f)* a leftover aggregate of an earlier build linked through `moreLinkObjs` instead of the current facet's (`-K leftover=1`) | `imagecheck: the link input `o` is not a native object of a module linked into `staleapp` …` |
| | *(build, PR 1f)* a C object with a weak definition of `S` (another prototype) and a call to it, linked after the facet object, directly or as an archive member; a caller object whose C file reaches `S` through a `weakref` alias spelled in two string literals, with and without the symbol trace's line for it | `the link input o has the symbol `S` (defined, weak), but it is neither a checked aggregate nor a checked caller object` (also for `lib.a(member)`) / `` … references `S`, but its C file … does not declare it `` / `the caller object o has the symbol `S` (undefined, weak): a caller may only reference a routine, by a global undefined symbol` |
| | *(build, PR 1f)* an image check that fails, after one that passed | no image record of the target is left |
| | *(build, PR 1f)* the reader's run on the image's modules lists a module whose routine has no aggregate, section, symbol or reference in the image | `` `S` is a routine of `M`, which is linked into `X`, but the `asm_extern.o` aggregate of `M` is not `` |
| | *(build, PR 1f)* the aggregate's binding: an inventory that is not the image's, or changed, or listing other records or routines; an image reader run with other records of the module; a changed member record or evidence | `… which is not a library inventory of this image` / `… is not the one the aggregate of `M` was checked against` / `… lists other records of `M` …` / `… are not those the reader found …` / `… : it is not the current build's` / `the member record of … is not the one its binding records` / `the evidence of `S` is not the one the binding … records` |
| | *(build, PR 1f)* two packages, each with a library `Caller`, one with a disallowed option | `asm_extern: C compiler option `-DSAMELIB_OPTION=1` is not allowed …` (with libraries identified by name alone, it was not checked) |
| | *(build, PR 1f)* `Routines:shared` and an executable `Routines_shared`, both image-checked; the executable's record put in the library's directory | separate directories and records; the replay rejects: `it is the record of another target` |
| replay | *(build, PR 1f)* `--image`: the scan inventory changed after the image check; an image record whose routine set is not the inventory's; a transitive `.olean` (`Kraken/Attribute.olean`) with another digest; the positive case, every digest of `replay.json` recomputed | `the inventory … no longer has the digest the image record lists` / `the routines of the image record are not those of its inventory` / `… is not the file the reader read` / all digests match |
| | *(build, PR 1f)* executables with `exeName` `image.json` and `replay.json`; a shared library with `moreLinkLibs`; an image record of another toolchain; a replay that fails after one that passed | the image in `elf/`, the records intact / `` `Linked:shared` links `moreLinkLibs` or extern libraries `` / `it was checked with another toolchain` / the earlier records and `replay.json` unchanged |
| | *(build, PR 1f)* the pinned Kraken at another revision, or with a tracked file changed (`tests/krakenpin`) | `the dependency `Kraken` (…) is at X, but `asm_extern` pins Y` / `… has changes to tracked files` |
| | *(build, PR 1f)* a root package named `Kraken` (`tests/samekraken`) | `the dependency `Kraken` of `asm_extern` resolves to the root package …`, before anything is built |
| binding | *(build)* the provider/consumer fixtures of §9.4 | as described there |
| CET | *(build)* default, `-z shstk` and `-z ibt` links | the output properties as §9.5 says; IBT-marked image reported. *(As implemented: LLD's `-z force-ibt` for `-z ibt`; the `-z shstk` link is a standalone checker fixture, since the supported invocation rejects the flag, §9.5)* |
| configuration | *(build)* `backend := .llvm` | `asm_extern: the LLVM backend is not supported (C backend only)` |
| | *(build)* `weakLeancArgs := #["-mabi=ms"]` | `asm_extern: `weakLeancArgs` must be empty (package `P` has `-mabi=ms`)` |
| | *(build)* `moreLeancArgs := #["-Dasm_extern_foo=other"]`; `moreLinkArgs := #["-Wl,--wrap=asm_extern_foo"]` | `asm_extern: C compiler option `-D…` is not allowed` / `asm_extern: `moreLinkArgs` must be empty` |
| | *(build, PR 1f)* incompatible→clean: build a caller with `weakLeancArgs := #["-mabi=ms"]`, remove the option, keep the stale `.c.o`, run `lake run asm_extern_imagecheck` | `imagecheck: caller object `Foo.c.o` does not match its checked recompilation`; after `lake build` recompiles it, the check passes and the output is correct. *(As implemented: `-fcf-protection=full`, since the toolchain's compiler rejects `-mabi=ms`; the untraced option does not make `lake build` recompile the object, so the fixture removes it first, as the error says)* |
| | *(build)* a cross-target configuration (`LEAN_CC` targeting `aarch64-linux-gnu`) | `asm_extern: target `aarch64-unknown-linux-gnu` is not supported (x86-64 Linux LP64 SysV, C backend only)` |
| facet | *(build)* private and public declarations, cache hit, transitive import, shared library | build and run, image check passes |
| | *(build)* a library with a routine and Lake's default native facets, linked into an executable (`NoFacet`, `nofacet_app`) | before the link: `asm_extern: `Cases.NoFacet` has `@[asm_extern]` routines, but the library `NoFacet` (package …) does not build them: its `nativeFacets` do not include the facet `asm_extern.o`, so the executable `nofacet_app` would not link …`, then the lakefile lines |
| non-vacuity | every accepted fixture | `Certified.exists_run foo._asm_verified ra` elaborates, giving the `Eventually` run, not just the precondition |
| end to end | *(build)* one fixture against this repository's `AsmExtern` module, from the attribute through the image check and replay | passes. This is the check that §16's scratch results carry over |

---

## 14. Trusted-base changes

The rows of PLAN.md's table that milestone 1 makes true, and the rows it adds or removes:

| Row | After milestone 1 |
|---|---|
| ~~`Kraken.X64.toATT`, and compiled code that runs it~~ | removed: `toATT` is not used |
| The Lean kernel | checks every generated declaration (forced, §5.1), and, for replay-checked builds, re-checks the non-pinned part of each certificate's closure against the pinned modules (§5.5) |
| Lean's compiler, including its call-site substitutions | **stated explicitly.** Which source-level calls of `foo` compile to a transfer to `S` (`@[csimp]`, `@[implemented_by]` and `@[extern]` anywhere, specialisation, inlining) is trusted, exactly as for all compiled Lean code. The guarantee is about transfers to `S` (§1) |
| Provenance of `.olean` files, native plugins and compiler extensions | **new.** For object- and image-checked builds: every contributing `.olean` was produced by an unmodified Lean with kernel checking on, and no plugin, `--load-dynlib` library or compiler extension loaded during elaboration altered the environment or the elaborator. For replay-checked builds, the first part is reduced to the pinned modules (`Init`, `Std`, `Lean`, `Kraken`, `AsmExtern` as built from their pinned revisions); for every other module in a certificate's closure, a skipped kernel check is detected. The second part remains, insofar as it could change what the reader or the replay reads |
| Process integrity during `evalExpr` | **new.** Compiled code that the freeze evaluates (§5.1, step 2) does not corrupt the elaborating process. A wrong *value* is caught by the kernel; a corrupted process could store a declaration that was never checked; replay re-runs the check, and rejects it if it is ill-typed |
| Compiled code of Init, Std, Lean and Kraken | only evaluates `prog` once. The kernel checks `prog = literal`, so a wrong value fails the build |
| Our emitter and GNU `as` agree with Kraken's reading | the emitter covers only §6.2. The object check decodes with LLVM and compares the comparison representation of §9.2 with the certified literal. The representation's immediate rule is proved against Kraken (`imm_interp_congr`) |
| The assembler, linker and loader place code as laid out | one section per routine, hidden binding, the image check (§9.3, §9.4) |
| Our own checkers | the attribute, `Freeze.lean`'s `unreifyProgram`, the facet, `asm_extern_read` (its certificate-type reconstruction, axiom walk and decoding), `asm_extern_objcheck`, `asm_extern_imagecheck` (including the checked link invocation and caller-object recompilation of §3.4), `asm_extern_replay`. The subset check is *not* in this row: it is kernel-checked, and its meaning is tied to Kraken by §7's lemmas |
| LLVM's decoder and the ISA documentation agree with hardware for the admitted rows | the per-row citations of §6.2 |
| A native transfer to `S` meets `SysV.Call` | B1–B13 of §3.3, within the supported configuration of §3.4 |
| A single-field structure is passed as its field (milestone 5c, §10.1) | **new.** Lean's C backend passes a structure with one relevant field as that field (`toImpureType`'s trivial-structure rule). Covers `Int8`–`Int64` (as their unsigned bits), `ISize`, `Char`, `Subtype` and user structures. The reader's final-signature check confirms the C type for each routine; that the instance's projection is the field's `Expr.proj` by `checkProjFn` (§10.1); the value is checked by the fixtures, from Lean and from C |
| An enumeration is passed as its constructor index (milestone 5c, §10.1) | **new.** Lean's C backend represents a value of an enumeration as its constructor's index (`ctorIdx`), in the C type of `impureTypeForEnum`. The C type is checked as above; that `ctorIdx` is the compiler's index (`cidx`) by `checkCtorIdx` (§10.1); the index in the register by the fixtures, on every constructor |
| A `Prop` argument is erased (milestone 5c, §10.1) | **new.** No C parameter is passed for it. The guarantee is about calls whose arguments satisfy it; compiled code obtains such a call only with a proof (code that uses `sorry`, an axiom or `unsafe` can call with a false one, and then the result is not specified). The routine returns from every entry state, so a violated precondition cannot make it fault |
| No other code of the image writes the routine's bytes, or the relocations and pointers that reach `S`, at run time | §1. The image's own code is trusted not to patch it (any FFI or linked C could, for example with `mprotect`); inline extern patterns cannot add such code (§8.3) |
| The stack budget `d ≤ 128` lies in the red zone | B4a, B4b. Since milestone 8a, `float-v1` routines store into the reservation and reload what they stored, so these also cover that its contents survive between the routine's own instructions (no signal handler or other code of the thread writes there; `docs/stack.md` §5) |
| Stack arguments are where the psABI puts them (milestone 8a) | **new.** B16: the arguments beyond the registers of their class are in the eightbytes above the return slot, in argument order. The count `k` is checked against the signature by the attribute and the reader; the placement is checked from C and from Lean by the fixtures (`docs/stack.md` §5, §8) |
| The layout of borrowed objects (milestone 8) | **new.** The offsets and field types of `lean.h`'s `lean_sarray_object` for `ByteArray` and `FloatArray`, of `lean_string_object` for `String` and of `lean_array_object` and the boxes of its elements for `Array` (`lean_box` for `UInt8` and `UInt32`, a constructor with the value at offset 8 for `UInt64` and `Float`), and for `FloatArray` and boxed `Float`s that `double` is binary64 stored little-endian (`docs/objects.md` §2), asserted against the toolchain's `lean.h` by `tests/abi`; the runtime's objects (each allocation path, the compacted form) are compared with the model by `tests/objects`, `lake test` and the FNV-1a demo |
| The `String` invariant (milestone 8) | **new.** A `String` object holds well-formed UTF-8, with `m_size` its number of bytes plus one and `m_length` its number of characters (`docs/objects.md` §3, §9). Lean's runtime keeps it and Lean's code relies on it; `tests/objects` and `lake test` check it for the runtime's constructors, for strings built by Lean code and for compacted strings |
| A borrowed object is live, 8-byte aligned, and its footprint does not change during the call (milestone 8) | **new.** The precondition describes the footprint (`m_size` and the data, for an array also the values in its elements' boxes, not the headers) as part of the caller's memory at entry, and the postcondition requires it unchanged (`docs/objects.md` §9). The header's `m_rc` may change, and is never read: `CertifiedFloat.firstReturn_frame` proves that a run in any larger memory reads only what the run in the footprint reads (`docs/objects.md` §4) |
| The supported CPU profile | x86-64-v1, the matrix of §6.2 |

The float profile's statement reads the bytes of a `byteArray` directive as `a.data.toList` in
`dataBytes` (`docs/floats.md` §2.2), where it used to read `a.toList`. This is a change in the
definition's text only: the two are equal (`FloatStep.dataBytes_eq_toList`), so the statement means
the same; it is made because `ByteArray.toList` is well-founded recursion, which the elaborator does
not unfold (so `decide` could not evaluate the profile check).

---

## 15. Open items, each an obligation of a named PR

The first review answered the original Q1–Q15, and the confirmation pass closed findings 7, 10,
11, 14, 16, 18 and 19 of the first review. Everything still open is listed here with the PR that
must discharge it (§17). None is left to "later".

| Item | Obligation | PR |
|---|---|---|
| `call_satisfiable_frame` (§3.1) | prove it (currently a statement) | 1a |
| the existing attribute's `Implements` matcher | update it for the new `stack` argument | 1a |
| hand-written reifier and decoder (§5.2) | write them, with the `unreify ∘ reify = id` test; the full freeze, with the `entry` conjunct, against this repository's `AsmExtern` | 1b |
| replay (§5.5) | base environment of pinned modules, conflict check, closure axiom walk, replay record, multi-module CI fixture with one subprocess per module | 1b (logical replay); binding the record to an image's inventory: 1f (done) |
| access rule (§7) | `div`/`idiv`, `shld`/`shrd`, `btc`; the full-width immediate `mov`; lifting through `eventually_of_interp`; the dispatcher; the stuttering lemma; the induction to the first `ret`; the external-`ra` boundary (§2.2) | 1c |
| per-row ISA citations and the edge-case corpus (§6.2) | write them | 1c (citations; verified in 2c); the difftest corpus, with milestone 4's difftest |
| verifying the per-row ISA citations (§6.2) | check every row of the table in `Rows.lean`, and the Q16 reading, against the Intel SDM and AMD APM, recording edition-specific references; fix or narrow any row that disagrees | 2c (done: SDM 325462-093US, APM 24594 rev. 3.39 and 24592 rev. 3.25; `btc` removed for its ZF, §6.2) |
| Q16: 32-bit zero-count shifts | if a citation settles the destination write in Kraken's favour, return `%cl` counts at 32 bits; otherwise they stay out | 2c (done: settled in Kraken's favour, `%cl` admitted at 32 bits, `Rows.lean`) |
| Kraken's ZF after `btc` | report upstream that Kraken keeps ZF, which the APM leaves undefined; return `btc` once Kraken makes it nondeterministic | a later profile revision |
| Q17: `xchg` | stays out of milestone 1; returning it needs a Kraken operand-order lemma | a later profile revision |
| Q13: `as` acceptance vs. `immFits` | measure GNU `as` on every admitted immediate range; tighten only where it refuses | 1d |
| comparison-representation congruence lemmas for the other immediate positions (§9.2) | prove them, or compare those positions exactly | 1d |
| reader (§8.2–8.3) | the correspondence, proof-policy and prototype checks; module-format part selection; the private-declaration fixture; the forbidden-axiom triple | 1e |
| Q19: reader cost | measure the per-library import on the test library and the examples; record it in the manual | 1e (measured, in the README's manual section: about 0.5 s of import and 0.3 s of checks per library, about 1.1 s per reader process, on every build) |
| override hygiene (§12 check 6) and fixtures 4d–4e | implement them | 1f (done: 4d in `tests/AsmExternTests/Errors.lean`, 4e in `tests/image-fixture`) |
| Q8: tracking granularity | keep library `needs`; no per-module mechanism exists in rc2 | 1e (documented in the README's manual section; not solved) |
| configuration (§3.4) | the exact allowlists and their fixtures | 1e |
| image-wide correspondence (§8.3) | scan every module linked into the image (not only those an audited library imports) for reserved extern symbols and inline patterns, and check the prototype of every reference to an `asm_extern_*` symbol against the reader's records | 1f (done: the reader runs on every linked module; the image check compares every caller C file's prototypes, §9.3) |
| workspace-wide configuration (§3.4) | check the options of every package, library and executable that contributes an object to the image, not only the defining and root packages | 1f (done: the configuration check runs for the library of every linked module, §3.4) |
| checked link invocation (§3.4) | the link performed by the image check, input hashes, recompiled caller objects, the incompatible→clean fixture | 1f (done, §3.4; with the toolchain's LLD) |
| replay binding (§5.5) | match the record's inventory and transitive `.olean` hashes to the image's build; record the ELF digest | 1f (done, §5.5) |
| image check, binding, CET (§9.3–9.5) | all of it, including the SHSTK note | 1f (done, §9.3–9.5) |
| `USize` (§2.4, §10) | accept `USize` arguments and results (the width argument in the canonical instance builder, the `size_t` probe) with the bit-63 fixture of §13 | 1g (done, §2.4, §3.4, §10, §13). Milestone 1 is complete once 1g lands with CI green |
| `USize` under `numBits = 64` (§2.4) | let canonical `USize` signatures carry `System.Platform.numBits = 64 → Implements …`, checked by the kernel and replay, with the premise discharged for the image by the runtime ABI check (§3.4), so that width-dependent wrapping arithmetic can be proved | milestone 9 (done, §2.4: the certificate of a `USize` or `ISize` signature is under the premise; `usizeAdd` and `usizeMul` proved) |
| Q18: an independent kernel for replay | not part of milestone 1 | — |

**Milestone-5 backlog** (`docs/floats.md`). Hardening ideas, recorded and not chased:

| Item | What | When |
|---|---|---|
| `float-v1` citations | verify the per-row SDM/APM citations of the SSE rows, as PR 2c did for `int-v1` | a milestone-2-style audit |
| SSE bitwise | admit `andps`/`xorps`/… once Kraken's `x64-sse-bitwise` is pinned | after it is upstream |
| integer constant loads | integer ALU instructions with a memory source (`andl .LC(%rip), %eax`, `addq 8(%r10,%rcx,8), %rax`); a `mov` of any width from memory is admitted (8- and 16-bit since milestone 8, `docs/floats.md` §6.2) | on demand |
| locality of indexed loads | prove that a run in a memory larger than the footprint reads what the run in the footprint reads (a frame lemma for Kraken's step, per row), so that the reads of an indexed load stay inside the constants for every frame, not only the empty one (`docs/floats.md` §6.3, §10). Stack accesses do not need it: their spans are fixed offsets from the entry `rsp` (`docs/stack.md` §3) | milestone 8 (done: `CertifiedFloat.firstReturn_frame`, `docs/objects.md` §4) |
| footprint corollary | state and prove the empty-frame case of `CertifiedFloat.firstReturn`: every read lies in the reservation, the return slot or the constants (today argued in `docs/floats.md` §6.3) | on demand |
| red-zone stores | stores to the `stack` reservation (unused by `float-v1`) | milestone 8a (done, `docs/stack.md`) |
| aligned constant loads | 16-byte `movaps .LC(%rip)`, which needs an alignment story for the data block | on demand |
| natural alignment of scalar constants | have the object check require each constant load's target to be aligned to its width (with an aligned section start), replacing assumption B15 (`docs/floats.md` §4) | on demand |
| `.byte` in `include_asm` | accept `.byte` so that constants can be written in the assembly file rather than as Lean `byteArray` directives (`docs/floats.md` §6.5) | on demand |
| `Float` | binary64 arguments and results (`docs/floats.md` §3.3) | milestone 5c (done) |

**Milestone-5c backlog** (§10.1). Recorded and not chased:

| Item | What | When |
|---|---|---|
| preconditions in the call | put the `Prop` arguments into `CallSpec`'s precondition, so that a routine may fault when called against them (an unchecked `div`); needs a change to `Implements`, its non-vacuity lemma and every proof's entry. Milestone 8 adds the mechanism to `float-v1` (`SysVFnF.Pre` on the frame, `docs/objects.md` §3), used for objects only | on demand |
| type arguments | `(α : Type)` arguments, which are erased but put the function's type in `Type 1`; needs universe-polymorphic `SysVFn`, `Implements` and certificates | milestone 9 (done, §10.3) |
| structures over floats | a single-field structure over `Float32` or `Float` (an argument premise is then not total, as `SysVSSE` assumes) | on demand |
| enumeration instances | a `deriving` handler for the `SysVScalar.enum` and `SysVScalar.ofField` instances | milestone 9 (ergonomics) |
| `Unit` | a one-constructor type as an argument (ignored) or result (`rax = 1`, `lean_box(0)`) | on demand |
| SDE difftest | every admitted SSE row under Intel SDE on several CPU models, with MXCSR status flags compared but not required | milestone 2's difftest |
| FTZ/DAZ at start-up | an image-level check that no `crtfastmath.o`-style constructor changes MXCSR (today excluded by the configuration and link-input rules, `docs/floats.md` §4) | on demand |

**Milestone-8 backlog**: `docs/objects.md` §10.

**Milestone-8a backlog** (`docs/stack.md`). Recorded and not chased:

| Item | What | When |
|---|---|---|
| frames beyond the red zone | `sub`/`add` of `rsp`, `push`/`pop`, a budget above 128 bytes; needs a stack-depth assumption in place of the red zone | on demand |
| more stack forms | stores of immediates, integer ALU rows with a stack operand (`addq -8(%rsp), %rax`), an index register with base `rsp` | on demand |
| `asm_vcgen` slots | accesses that overlap two slots or reuse part of one, and loads of part of a stack argument word (today an error; such routines are proved by hand) | milestone 9 (ergonomics) |
| aggregates on the stack | arguments of memory class (structures passed by value) | with Lean objects (milestone 8) |

---

## 16. What was elaborated and measured

All against Lean `v4.37.0-rc2` and Kraken `75260379d`, in a scratch Lake project that imports
the predecessor package `AsmExtern` (§ Sources), not this repository's library. The end-to-end
fixture of §13 is what checks the results below against the real module, and the full freeze is
not "elaborated" until it passes.

| Item | Status |
|---|---|
| `maxStack`, `ImplementsWith`, `Implements`, `Implements.intro`, the two named-argument `example`s (§2.1) | elaborated |
| `usize_toUInt64_surj`, `usize_toUInt64_inj` (§2.4) | elaborated and proved |
| `usize_toUInt64_add`, `usize_toUInt64_sub`, `usize_toUInt64_mul` under `numBits = 64` (§2.4) | elaborated and proved |
| `entryState`, `call_satisfiable` (§3.1), `Implements.exists_run` (§3.2) | elaborated and proved |
| `call_satisfiable_frame` (§3.1), in the strengthened form | statement elaborated (`sorry`); proof is PR 1a's |
| `unitLayout`, `Directive.isData`, `size_unitLayout_le`, `mkLayout`, `Closed`, the `dup` lemma (§4) | elaborated and proved. Layout for 502 directives: 58 ms; direct `decide` on `size`: 16 s |
| `Certified` (§5.1), and `Certified.exists_run`, which returns the full `Eventually` run of `Implements.exists_run` (the previous scratch version concluded only `Call ∧ True`) | elaborated and proved |
| freeze prototype (§5): `evalExpr`, reification via Kraken's derived `ToExpr` with the `Int64` numerals rewritten to the canonical form, `addDecl` of `prog = lit` with `Elab.async := false`. It checks `prog = lit` only, **without** the `entry = elit` conjunct, and is not the hand-written reifier | elaborated. 7 directives: 1 ms; 502 directives: 25 ms. `#print axioms`: none. Opaque and `implemented_by` cases rejected by the kernel (by calling the command directly, not through the attribute); structural recursion accepted; `termination_by n` accepted (2 ms); lexicographic measure rejected |
| `debug.skipKernelTC`: a false theorem added with checking skipped, reported axiom-free; rejected by `leanchecker` and by a closure replay script into an *empty* environment, one process per root (§5.5) | observed. Closure of a frozen theorem: 556 constants, about 4 s including the import. Not the pinned-base replay of §5.5 |
| `IntProfile` (§6.1) and its three fixtures | elaborated, for the previous revision's `count` and widthless rules. `admits` on 502 directives by `decide +kernel`: 366–445 ms |
| Kraken's parser gives `cld`, `nop`, `jmp`, `jcc`, `ret` the width `W64` | observed |
| `NoData`, `Leaves`, `tree`, `Quiet`, `QuietK`, `rsp_set`, the `Quiet` lemmas listed in §7 (with `imul` split into the two- and three-operand forms), `retCell_load`, `slot`, `require_access_single`, `ret_of_call`, `QuietK` for `lea`/`add`/`jcc`, `directives_noData` (§7) | elaborated and proved (no `sorry`). The revised `admits` was also elaborated by the review, which checked that it rejects `shll %cl, %eax` and `xchg` |
| `div`/`idiv`, `shld`/`shrd`, `btc` quiet lemmas; the rest of §7's "what remains" | not done |
| `imm_interp_congr` (§9.2) | elaborated and proved |
| assembler/decoder aliases of §9.2's table; `xchgl` operand order | observed (`as` 2.41, `llvm-objdump` 15) |
| manifest as a declaration in a `module`, read back from all three parts without a cast; a private declaration's manifest name is `_private.<M>.0.<X>._asm_manifest`, only in `.olean.private` | observed |
| reader-process prototype (§8.2): `importModules` finds private manifests, enumerates extern registrations with `getExternNameFor`, reads `getImpureSignature?`; a missing `.olean.private` or `.olean.server` fails the import | observed |
| scalar `@&` gives `borrow = true`, and `false` under `ignoreBorrowAnnotation` (§10) | observed (final impure signature, read by a separate importing script). The scratch module was built with the old double-compiling probe attribute, whose panic is in its build log; this measures the bits, not the new attribute |
| a hidden routine in a static `ET_EXEC` is `GLOBAL HIDDEN`; in a shared library, `LOCAL` | observed (GNU `ld` 2.41) |
| `compileDecls` inside an attribute panics at `.olean` write; C prototype lines (§10) | observed |
| `as --64 -mx86-used-note=no`, `llvm-objdump -d -r`, `llvm-readobj --elf-output-style=JSON` on a sample routine (§9) | observed |
| GNU `ld` 2.41 accepts `-z pack-relative-relocs`, `-z ibt`, `-z shstk` | observed |
| a `.hidden` routine linked into a shared library with a `-fPIC` C caller: `.symtab` has it as `STB_LOCAL`, `.dynsym` has no entry, no dynamic relocation names it, and the caller object's relocation is `R_X86_64_PLT32`; `leanc -dumpmachine` prints `x86_64-unknown-linux-gnu` | observed (GNU `ld` 2.41) |
| Lean images are linked by the toolchain's `clang` with `-fuse-ld=lld` (LLD 23), with `--gc-sections`; hidden routines are `LOCAL HIDDEN` in a PIE, a shared library and a `-no-pie` `ET_EXEC`; LLD accepts `-z shstk`, `-z force-ibt` and `-z pack-relative-relocs` (not `-z ibt`) | observed (this repository, PR 1f) |
| recompiling a module's C file with the arguments of `Lake.Internal.buildLeanO` gives a byte-identical object, also with another output path | observed (this repository, PR 1f) |
| `lake run asm_extern_imagecheck asm_extern_demo`: 73 C objects recompiled, the reader on every linked module, one link | about 75 s in total; the checker about 7 s |

Not elaborated in the scratch project: the hand-written `reifyProgram`/`unreifyProgram` (§5.2),
the emitter (§9.1), the reader, object and image checks as executables (§8.2–9.3), the facet
changes (§11), the configuration checks (§3.4) and the attribute (§12). Of these, PRs 1b, 1d and
1e implemented all but the image check in this repository, and PR 1f the image check, with the
fixtures of §13.

| Item (this repository, PR 1e) | Status |
|---|---|
| Q19: `asm_extern_read` on `AsmExternTests` (16 modules, 12 routines, 72 imported modules outside the toolchain) | import 480–500 ms, checks about 280 ms, about 1.0 s per process, 1.1 GB peak resident (mostly the memory-mapped `.olean` files of Lean and Kraken). A no-op `lake build` of the repository, which runs both facets for every test module, takes about 5.5 s |
| Q19: `asm_extern_read` on `tests/downstream` (1 module, 2 routines, 56 imported) | import about 510 ms, checks about 260 ms, about 1.1 s per process; a no-op `lake build` takes about 2.2 s |
| the reader's axiom walk, shared across a library's certificates | checks fell from 2.5–2.7 s to 0.3 s on `AsmExternTests` |

---

## 17. Splitting milestone 1

This is too much for one PR, and some parts can only be built once others exist. The order below
is the one the confirmation review proposed. Each PR keeps CI green, lands with the fixtures for
the checks it adds (no fixture lands before its check), and earns exactly the claim in its last
column. The milestone-1 guarantee of §1 is claimed only after 1f, and for `USize` only after 1g; milestone 1
is complete after 1g. *1g supplies the last listed deliverable: milestone 1 is complete once 1g
lands with CI green. The ISA citation audit stays with milestone 2 (§15); PR 2c did it.*

| PR | Content | Claim it earns |
|---|---|---|
| **1a. Statement** | `maxStack`, `ImplementsWith`, `Implements` with the stack conjunct; `USize` with its round-trip lemmas; `call_satisfiable`, `call_satisfiable_frame` (proved), `Implements.exists_run`; `unitLayout`, `size_unitLayout_le`, `mkLayout`; port of the existing proofs; the existing attribute's `Implements` matcher updated for the new `stack` argument; fixtures 1a–1d | The specification statement is bounded and non-vacuous in the model. The native artifact is still produced by the milestone-0 pipeline, so no new claim about it |
| **1b. Freeze, subset, certificate, logical replay** | the hand-written reifier and decoder (§5.2); `_asm_frozen`, `_asm_subset`, `_asm_layout`; `Certified` and `_asm_verified` with forced kernel checking and the certificate axiom audit; the `IntProfile` subset (§6) and its fixtures, including 2a and 2b (this PR is where a duplicate label is rejected); the freeze unit tests (§5.6); `asm_extern_replay` against the pinned modules, with its CI job | `_asm_verified` is a kernel-checked theorem about the literal (a model theorem), and its closure replays against the pinned modules. The old emitter and facet still produce the native artifact, so no object-checked status |
| **1c. Access and first-return proofs** | every `Quiet` lemma including `div`/`idiv`, `shld`/`shrd`, `btc`; `ret_of_call`; the dispatcher; lifting through `eventually_of_interp`; the stuttering lemma; the induction to the first `ret` and the external-`ra` boundary (§2.2, §7); the per-row ISA citations; Q16 | In the model, every execution of an admitted, certified routine from `SysV.Call` with an external `ra` issues no data request before its first `ret`, reads exactly the slot there, and ends in the postcondition. Still no claim about bytes. The SHSTK note is deferred to 1f |
| **1d. Emitter and standalone object check** | `Emit.lean` with `.hidden` and `.L` labels; `asm_extern_objcheck` with the comparison representation and the physical layout, tested on unit inputs; `imm_interp_congr`; Q13; the source-only emitter-fault fixture and the alias fixtures | The object checker accepts exactly the objects that match a given literal, on unit inputs. No public status: nothing yet ties its input to an audited certificate |
| **1e. Reader integration, correspondence, configuration** | `asm_extern_read` (§8.2–8.3) replacing the cast, with the proof-policy and prototype checks; module-format part selection; the expected-object records, evidence produced by objcheck after comparison, and the `ld -r` member records; signature checks (§10, all three parts); the configuration checks of §3.4; `include_asm`'s directive table, `inputs`, `extraDepTrace` and the `needs` setup; fixtures 7, 8a–8c, 9a–9b, the correspondence rows (joint fault, prototype mismatch, missing pair, reserved prefix, forbidden-axiom triple), the reader rows and the configuration rows other than incompatible→clean | **Object-checked**: the facet's object for each routine matches the literal of a certificate that passed the reader's audit, built in the supported configuration |
| **1f. Image, binding, CET, replay binding** | `asm_extern_imagecheck` and `lake run asm_extern_imagecheck`, with the checked link invocation (input hashes, recompiled caller objects, the incompatible→clean fixture), link-map provenance and the ELF checks of §9.3; binding (§9.4) and its fixtures; the SHSTK note with the empty-object, `ld -r` and forced-link tests (§9.5); binding the replay record to an image's inventory, transitive `.olean` hashes and ELF digest; the end-to-end fixture against this repository's `AsmExtern`; the manual's account of the three build levels | **Image-checked**: the guarantee of §1, for images that pass. **Replay-checked** for an image whose exact inventory and `.olean` inputs were replayed against the pinned modules |
| **1g. `USize`** | `USize` arguments and results (§2.4, §10): the width argument in the canonical instance builder, the `size_t` probe, the bit-63 fixture of §13. *(Done: also the attribute's `numBits` refusal, and the `numBits` check of the configuration, §2.4, §3.4)* | The guarantee of §1 for routines with `USize` in their signature. Milestone 1 is complete after this PR |
