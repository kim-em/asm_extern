<!-- Copyright (c) 2026 Lean FRO, LLC. Released under Apache 2.0 license as described in the file LICENSE. -->

# Milestone 1 design note: soundness closure

Status: draft, for the milestone-1 design gate (PLAN.md, *Process → Design gates*). Nothing here is
implemented yet. This revision addresses the first adversarial review. Once that review's
findings are resolved, this note is the specification that the milestone-1 PRs implement. §17
splits the milestone into ordered PRs.

Scope: the **integer profile** only. Its arguments and results are `UInt8`, `UInt16`, `UInt32`,
`UInt64`, `Bool` and `USize`, all in general-purpose registers. Its routines are leaf routines with
no memory operands. Floats (milestone 5) and borrowed objects (milestone 8) change this note
where marked, and get their own design notes.

Sources. Line numbers refer to:
- this repository at `8cc9d42` (`main` after milestone 0);
- Kraken at the pinned commit `75260379d` (`kim-em:bump/v4.37.0-rc2`);
- Lean `v4.37.0-rc2` (`src/lean/...`, Lake under `src/lean/lake/Lake/...`).

Snippets marked **[elaborated]** were type-checked against Lean `v4.37.0-rc2` and Kraken
`75260379d`, in a scratch Lake project that is not part of this PR. That project imports a
**predecessor** of this repository's library (package `AsmExtern`, with the same `SysVScalar`,
`Holds`, `SysVFn` and `argRegs` definitions), not this repository's `AsmExternal` module. §16 lists
exactly what was checked, against which artifact. Snippets marked **[statement]** were elaborated
with `sorry` proofs. Unmarked snippets are specifications that have not been elaborated.

---

## 1. What milestone 1 closes, and what it guarantees

| Hole in milestone 0 | Where | Closed by |
|---|---|---|
| `Implements` is `∃ d, …`, with no bound on `d`. A `d` near `2^64` makes the reservation overlap the return slot, so the precondition is unsatisfiable and any program "implements" anything | `AsmExternal/Spec.lean:76-85` | §2: `d` is a named argument with `d ≤ 128` inside the statement. §3: a satisfiability lemma |
| `∀ [WellFormedLayout prog]` is vacuous when `prog` has duplicate labels (no such instance exists) | `Spec.lean:78`, Kraken `Layout.lean:104-106` | §4: the attribute constructs the layout in the kernel |
| The linked text is `toATT prog`, computed by compiled code | `AsmExternal/Attr.lean:162-163` | §5: the freeze, a kernel-checked `prog = literal`. §8–9: the object is checked against the literal in the kernel-checked certificate |
| `toATT` prints `.align` (from `nopalign`) and `nop n`, and prints every program label as a raw assembler name (`l:`, `PrintATT.lean:186`). A label or branch target is then resolved by `as`/`ld`, not by Kraken: a jump to an undefined label becomes a reference to an outside symbol. The attribute exports the routine through `.globl sym` and `.set sym, entry` | Kraken `X64/PrintATT.lean:131-139, 183-193`; `Attr.lean:112-121` | §6: the subset. §9: our own emitter with `.L` labels |
| Non-standard axioms only warn | `Attr.lean:150-157` | §12: a hard error |
| Kernel checking can be skipped: `addDecl` passes `!debug.skipKernelTC` to the kernel (`AddDecl.lean:27-38`), and a proof added that way has no axiom to detect | Lean | §5.5: forced checking for the generated declarations, a closure replay in a fresh environment |
| No arity-0 check (the C backend declares a nullary extern as a variable) | `Attr.lean:139-141`; Lean `Compiler/LCNF/EmitC.lean:495-498` | §10 |
| No check of the compiler's lowered signature | — | §10 |
| No check of which binary calls the routine, or how | — | §3.4 (configuration), §9.4 (binding) |
| The facet casts erased entries with `unsafeCast`, treats a missing extension as "no entries", and exits early before the target check | `lakefile.lean:43-45, 57-62` | §8, §11 |
| `include_asm` silently drops every line that starts with `.` and has no `:`, including alignment and data directives | `AsmExternal/Include.lean:36`, Kraken `Parser.lean:84-87` | §11 |
| `include_asm` files are not tracked by Lake | `Include.lean` | §11 |

**The milestone-1 guarantee.** Let `@[asm_extern spec] def foo := P` be accepted. Consider a
final ELF executable or shared library built by Lake in the supported configuration (§3.4). If its
image check passed (§9.3), then every call to `foo` from Lean-compiled code **in the same ELF
component** executes the checked routine, and returns `P`'s value on the call's arguments, under
the trusted-base rows of §14. Builds come in three levels, and the manual names them:
- *object-checked*: the facet ran. The object matches the certified literal (§9.2);
- *image-checked*: in addition, the final image passed §9.3. This is the level the guarantee
  above is stated at;
- *replay-checked*: in addition, `lake run asm_extern_replay` re-checked every certificate's
  declaration closure in a fresh kernel environment (§5.5). This removes the trust in the
  provenance of the contributing `.olean` files.

Out of scope for milestone 1, and diagnosed where detectable (§9.4): calls from another ELF
component (another shared library, including the dynlibs of precompiled modules), calls through a
function pointer, indirect entry under IBT, the interpreter, and Lake's LLVM backend.

---

## 2. `Implements`

### 2.1 Definition [elaborated]

The argument and result classes (`SysVScalar`, `Holds`, `SysVFn`, `argRegs`) stay as in
`AsmExternal/Spec.lean:42-72`. `USize` is added in §2.4. Only the top-level statement changes.

```lean
namespace AsmExternal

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
- **The boundary is the first return.** `Eventually` may stop at the first state that satisfies
  the postcondition, and `CallSpec` identifies that state only by `pc = ra`. Before the first
  `ret`, `rsp` equals its entry value (§7), so no such state satisfies `rsp = t.rsp + 8`. The
  state that the theorem describes is therefore the one immediately after the first `ret`, which
  is where the real caller's continuation runs (B2).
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
| B2 | On entry, the 8 bytes at `rsp` hold a return address `ra`. Transferring control to `ra` with `rsp + 8`, and with the registers of B8 preserved, resumes the logical caller's continuation. This holds for a `call` and for a tail call (`jmp S`), where the slot holds the tail-calling function's own return address | psABI §3.2. The C compiler may emit either form for a call to an `extern` function (`EmitC.lean:640-663`); the review observed a tail `jmp` |
| B3 | On entry, DF is clear, and the caller expects it clear on return | psABI §3.2.1, *Registers* ("The direction flag DF … must be clear … on function entry and return") |
| B4a | *(ABI)* The 128 bytes `[rsp − 128, rsp)` are not modified by signal handlers or other asynchronous code of the same thread, and the caller keeps no live data below its own `rsp` across the call | psABI §3.2.2, red zone. A caller's red zone is dead at a call, since the callee may clobber it |
| B4b | *(environment)* Those 128 bytes are mapped and writable, and no other thread reads or writes them while the routine runs | the runtime's stacks (main thread and Lean task threads), and the absence of cross-thread stack sharing |
| B5 | The 8-byte return slot is mapped and readable (the caller just wrote it) | B2 |
| B6 | The routine's code is mapped executable and is not modified during the call | the loader, W^X, §9.3's `PF_X`/no-`PF_W` segment check |
| B7 | The argument registers hold the Lean C representation of each argument in their low bits (`uint8_t` for `Bool`/`UInt8`, …, `size_t` for `USize`). Nothing is assumed about the upper bits. For `USize`, `size_t` is 64 bits (`numBits = 64`, §2.4) | Lean's C ABI (`EmitC.lean:490-512`) and the psABI scalar classification. Clang's unwritten extension of narrow arguments to 32 bits is *not* assumed |
| B8 | The caller expects `rbx, rbp, r12–r15`, `rsp`, DF, the MXCSR control bits and the x87 control word preserved, and nothing else. The integer profile contains no instruction that writes MXCSR or the x87 control word | psABI §3.2.1, *Register usage* figure. CPU documentation for the admitted instructions (§6) |
| B9 | A result is read from the low bits of `rax` that its C type covers (8 bits for `uint8_t`, …) | psABI. For `Bool`, Lean's C reads a `uint8_t` that is 0 or 1, which is `Holds` for `Bool` |
| B10 | Execution is single-threaded with respect to the routine's own state: no other agent changes its registers. Signal handlers restore every register and flag they change | the kernel's signal delivery and `sigreturn` |
| B11 | No unwinding: no exception, `longjmp` or asynchronous cancellation unwinds through the routine. It has no unwind tables (§9.1) | PLAN.md's no-unwinding assumption. Lean's C code does not use C++ exceptions or `longjmp` across externs |
| B12 | The caller was compiled by Lean's C backend and a C compiler targeting x86-64 Linux LP64 SysV, with no ABI-changing flags | §3.4, checked by the build |

What the row does *not* need: anything about memory outside the return slot and the
reservation (the integer profile never touches it, §7), or anything about the caller's frame.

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
- **Flags.** `leancArgs`, `moreLeancArgs` and `weakLeancArgs` (`Config/LeanConfig.lean:188-202`),
  and the link arguments, pass an allowlist of ABI-neutral options (`-O*`, `-g*`, `-D*`, `-U*`,
  `-I*`, `-W*`, `-fPIC`, `-fstack-protector*`, `-f[no-]omit-frame-pointer`, `-march=x86-64*`,
  `-mtune=*`, and Lake's own defaults). Anything else is an error naming the option, including
  every calling-convention option (`-mabi=ms`, `-m32`, `-mx32`, `-mregparm`, `-ffixed-*`,
  `-fcall-saved-*`, `-fcall-used-*`). `weakLeancArgs` normally does not enter Lake's trace, so
  the facet adds all of them, with `LEAN_CC` and `-dumpmachine`, to its own trace.

In the review, the same four-argument C prototype compiled with GCC under SysV and under `-mabi=ms` put its first
argument in `edi` and `ecx` respectively, so this is not hypothetical. The cross-target fixture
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

   theorem foo._asm_verified : AsmExternal.Certified lit elit foo n :=
     ⟨foo._asm_frozen.1 ▸ foo._asm_frozen.2 ▸ spec, foo._asm_subset, ⟨foo._asm_layout⟩⟩
     -- sketch; the kernel also checks `f ≡ foo` and that the spec's stack argument ≡ `n`
   ```

   Its type mentions only `Certified`, the canonical `SysVFn` instance for `foo`'s type, the
   literal, the entry string literal, the constant `foo` and the raw numeral `n`. The build reads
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
  2 ms). The same program with a lexicographic measure `(n, m)` failed the kernel equality with
  "declaration type mismatch". Both outcomes are sound, and both are pinned as fixtures. The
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
- **Replay.** `asm_extern_replay` is an executable of this package. For each module it is given,
  it imports the module in a fresh process, collects the dependency closure of every
  `X._asm_verified` (constants used by types and values, plus each inductive's constructors and
  recursors), and replays that closure into an empty kernel environment with
  `Environment.replay`, the same function rc2's `leanchecker` uses (`LeanChecker.lean:17-45`).
  It then repeats the axiom audit on the replayed closure, with no imported summaries. It runs in
  CI for every test module, and downstream as `lake run asm_extern_replay [modules…]` (by default,
  every module with an `asm_extern` certificate). [elaborated, as a scratch script: the closure
  of a frozen theorem had 556 constants and replayed in about 4 s, including the import. The
  closure of `uses_bad` above was rejected with "(kernel) declaration type mismatch, 'bad' has type
  Eq 1 1 but it is expected to have type Eq 1 2".]
- rc2's `leanchecker` docstring calls it "not an external verifier". Replay is the same: it
  re-runs Lean's kernel on the declarations as stored. It removes trust in how the `.olean` files
  were produced (skipped checks, environment manipulation by a contributing module). It does not
  remove trust in the kernel, or in the reader that decodes the certificate (§14). Running an
  independent kernel (`lean4lean`, also shipped with rc2) on the same closure is a possible later
  addition.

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

The subset is a Boolean function in `AsmExternal`, and `foo._asm_subset : admits lit elit = true`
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

/-- The masked count (`count & 31`, or `& 63` at 64 bits) of an immediate must be non-zero, and a
`%cl` count is not allowed at 32 bits (see the table). -/
def count (w : Width) : ShiftCountExpr → Bool
  | .cl => w != .W32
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
  | .btc d s => rmWr d && wide w &&
      (match s with | .regOrMem m => rmRd m | .imm (.int64 i) => 0 ≤ i.toInt && i.toInt < 256 | _ => false)
  -- operation width fixed at W64 for the forms whose width index Kraken ignores
  | .cld | .jcc _ _ | .jrcxz _ | .ret | .nop 1 => w == .W64
  | .jmp (.rel (.sub (.label _) .after_current_instruction)) => w == .W64
  | _ => false                                  -- includes `xchg` (see the table)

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

def admits (p : Program) (entry : Kraken.Label) : Bool :=
  p.head? == some (.label entry) &&                              -- entry is the first directive
  ((p.reverse.dropWhile isLabel).head?.map isRet).getD false &&  -- the last instruction is `ret`
  (trailingLabels p).all (· ∉ p.usedLabels) &&                    -- nothing jumps past it
  p.all directive &&
  p.usedLabels.all (· ∈ Kraken.Program.labels p) &&               -- closed
  (Kraken.Program.labels p).Nodup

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
| `shl`, `shr`, `sar`, `rol`, `ror`, `rcl`, `rcr` | admitted | reg. Count: an immediate whose masked value is non-zero, or `%cl` at widths 8, 16 and 64. Kraken preserves the flags for a masked count of zero, and makes `rcl`/`rcr` OF nondeterministic for masked counts other than 0 and 1 (`Semantics.lean:642-728`). At 32 bits, Kraken's zero-count path writes the destination, zero-extended. One CPU (AMD Zen 4) was observed to clear the upper half for all nine shift and rotate families at `%cl = 0` and `32`, but until a citation settles it, a possibly-zero count at 32 bits is outside `int-v1` |
| `shld`, `shrd` | admitted | `w ≥ 16`, reg, reg, count as above. For counts greater than the width, Kraken makes both the result and the flags nondeterministic (`Semantics.lean:577-600`) |
| `bswap` | admitted | `w ∈ {32, 64}` (16-bit `bswap` is undefined in the SDM) |
| `tzcnt` | rejected | BMI1. On older CPUs the encoding executes as `bsf`, with different results |
| `lzcnt` | rejected | LZCNT. Executes as `bsr` on older CPUs |
| `popcnt` | rejected | POPCNT, x86-64-v2 |
| `bsf`, `bsr` | rejected | Kraken leaves the destination unchanged for a zero source (`Semantics.lean:754-765`), which the SDM documents as undefined. A proof could rely on behaviour that is not architectural |
| `btc` | admitted | `w ≥ 16`, reg dst, reg or imm8 bit index. Only the register form, which has no memory access |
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
FPU, FXSR, MMX, OSFXSR, SCE, SSE, SSE2). `#asm_extern_info` reports the profile. The table above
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

/-- `ret` with an intact return cell: exactly the slot read, then the transfer to `ra` with
`rsp + 8` and memory unchanged. [proved] -/
theorem ret_step [Labels] (s : MachineData) (p : Std.Rco Int64) (ra : Int64)
    (hload : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some ra.toBitVec.toInt) :
    tree (.regular .W64 .W64 .ret) s p =
      .require_exec_access p (fun _ =>
        Kraken.require_access .require_read_access s.regs.rsp.toBitVec 8 (fun _ =>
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
- the closed form `Quiet` for every admitted non-`ret` row except `div`/`idiv`, `shld`/`shrd` and
  `btc`: `mov` and the binary operations `add`, `sub`, `adc`, `sbb`, `and`, `or`, `xor` (reg
  destination, reg or imm source, any width), `cmp`, `test`, `setcc`, `inc`, `dec`, `neg`, `not`,
  `cmovcc`, `movzx`, `movsx`, `lea` (any width), `jmp` (the admitted form), `jcc`, `jrcxz`, `cld`,
  `nop 1`, `mul`, `imul1`, `imul` (two- and three-operand), `shl`, `shr`, `sar`, `rol`, `ror`,
  `rcl`, `rcr`, `bswap`, and `xchg` (for when it returns). Each is a few lines of `simp`, one
  theorem per row group;
- `ret_step` above;
- the continuation form `QuietK` for `lea`, `add` and `jcc`, with the same proof scripts, and
  `directives_noData`;
- `imm_interp_congr` (§9.2): Kraken reads an immediate only through its truncation to the operand
  width.

**What remains** (milestone 1c, §17):
- `div`/`idiv` (the kernel reports "deep recursion detected" on the direct `simp` proof; the plan
  is to split on the divide-error branch first), `shld`/`shrd` (`simp` leaves goals open) and
  `btc` (not attempted);
- `QuietK` for every admitted non-`ret` row, porting the closed-form proofs. The closed form does
  not compose, because `Instr.interp` continues into the next directive through `next` within one
  `step` (`Directives.interp`, `Semantics.lean:976-982`);
- a continuation form of `ret_step`, and the lemma that `RetCell ra rsp ⋆ …` gives its `hload`;
- the dispatcher from `admits p entry = true` to "every instruction of `p` is a label, a
  `QuietK` instruction or `ret`";
- composition through `Executable.step` (`Semantics.lean:1002-1004`, with `directivesAtAddress`, `Layout.lean:190`), and
  the induction from `SysV.Call` to the first `ret`.

Together these give the rule along every execution, and with it the first-return boundary of
§2.2: until the first `ret`, `rsp` is the entry `rsp` and memory is unchanged, so the return slot
still holds `ra`, and that `ret` reads it and transfers to it. B5 says that slot is readable. So no
accepted routine can fault on a memory access, whatever its proof relies on.

**What changes later.** Milestones 5 and 8 add data reads (the routine's constants, a borrowed
object's readable footprint) and writes to the reservation `[rsp − d, rsp)`. `NoData` becomes a
predicate listing the permitted spans per kind (read or write), with the full byte span of every
access, including read-modify-write. The `QuietK`/`ret` structure stays.

---

## 8. The manifest and the certificate reader

### 8.1 Format

One JSON document per `@[asm_extern]` declaration, produced with `Lean.Json`
(`Lean.Data.Json`, available to lakefiles and executables alike). Version 1:

```json
{
  "schema": "asm_extern.manifest",
  "version": 1,
  "module": "Demo.Double",
  "decl": "double",
  "symbol": "asm_extern_double",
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
    "cPrototype": "uint64_t asm_extern_double(uint64_t);"
  },
  "prototype": "double_prototype",
  "spec": "double_spec",
  "certificate": "double._asm_verified",
  "inputs": [],
  "source": "# asm_extern emitter 1 …\n",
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

### 8.2 Where it is stored, and how the build reads it

The attribute stores the text as a declaration `foo._asm_manifest : String` (a
`noncomputable def` whose value is a string literal), next to the certificate
`foo._asm_verified`. Both are added inside `withExporting`. For a private `foo`, both names are
private (`_private.<Module>.0.foo._asm_manifest`) and exist only in the module's `.olean.private`
part [observed]. The environment extension `AsmExternal.manifestExt` keeps the names, for in-Lean
tools (`#asm_extern_info`, the difftest generator).

**The reader process.** `asm_extern_read <module>…` is an executable of this package. The facet
runs it once per library, as a separate, short-lived process. It imports the modules with
`importModules`, which gives typed access to every constant, private ones included, and to the
compiler's typed environment queries. It writes owned JSON (§8.3) to a file and exits. So:
- no `unsafeCast` and no `EnvExtensionEntry` appears anywhere;
- no compacted-region lifetime question arises in the facet. The regions live in the reader's
  address space, and process exit reclaims them. (The previous revision freed regions in the
  facet after copying strings, and kept region-backed `Name`s alive as map keys. That is gone.)

[elaborated, as a scratch script: importing a `module` file from a non-module importer found
`foo._asm_manifest` and `_private.M1Design.ManifestUse.0.bar._asm_manifest`. It enumerated the
extern registrations `pubf ↦ asm_extern_pubf` and `_private.M1Design.ExtUse.0.privg ↦
asm_extern_privg` with `getExternNameFor`. It read the final impure signatures with
`getImpureSignature?` (§10).]

**Exact artifacts.** The facet fetches the module's `olean`, `olean.server` and `olean.private`
facets (`Build/Facets.lean:160-166`) as job dependencies, rather than testing which files exist.
In rc2, importing a module whose `.olean.private` or `.olean.server` part is missing fails with
"failed to open file …" [observed, by deleting the parts], so a cache restore that lost a part
fails closed in the reader. The reader also checks that the part hashes match the ones Lake
recorded (`*.olean.hash`), so a mismatched set fails with a message naming the module.

### 8.3 Correspondence checks

For each module, the reader computes three sets of declarations, and requires them to be equal:
- `E`: the declarations of the module that have an extern registration (`getExternNameFor env
  `c X`) whose symbol starts with `asm_extern_`, the reserved prefix;
- `C`: the `X` for which `X._asm_verified` exists;
- `M`: the `X` for which `X._asm_manifest` exists.

Then, for each `X`:
- `X._asm_verified` is a theorem (`ConstantInfo.thmInfo`), and its type is *equal* (up to binder
  names, `Expr.eqv`) to the type the reader reconstructs from the manifest:
  `@AsmExternal.Certified α inst lit elit (.const X []) (.lit (.natVal n))`. Here `α` is built from
  `signature`, `inst` is the canonical `SysVFn` instance term for `α` (the same builder as §12,
  check 5), `lit` is `reifyProgram` of the manifest's `program`, `elit` is the string literal
  `entry`, and `n` is `stack`;
- the extern symbol of `X` is `X.mangle "asm_extern_"`, equal to the manifest's `symbol`, and
  symbols are unique across the library;
- `decl = X` and `module` is this module.

The reader then emits, for each routine, the **certified literal**: `unreifyProgram` applied to
the third explicit argument of the certificate's type. The object check takes that literal as its
input (§9.2). So an error that changed an operand in both the manifest's `program` and the emitted
`source` makes the object disagree with the certificate, and the build fails. A manifest without
a certificate, a certificate without a registration, or a hand-written
`@[extern "asm_extern_…"]` with neither, fails the set equality.

The reader writes the library's **inventory** (symbols, owning modules, certificate names) and
one evidence file per routine (the certified literal, the checked object's hash, size and section
bytes). Both are declared build outputs of the facet, so a cache restore must produce them, and
the image check (§9.3) consumes them.

---

## 9. The emitter, the object check and the linked-image check

### 9.1 The emitted text

Kraken's `toATT` is not used. `Emit.lean` is a printer for exactly the admitted forms of §6.2, with
a version number (`emitterVersion = 1`, recorded in the manifest and the build trace). For symbol
`S` and labels numbered in order of definition (the entry label is number 0), the file is:

```
# asm_extern emitter 1: `double` in module `Demo.Double`. Generated; do not edit.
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

`asm_extern_objcheck <evidence.json> <S.o>` is a Lean executable of this package. It imports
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

Measured on a sample (with `as` 2.41 and `llvm-objdump` 15): `jmp .LS_1` to the next instruction
assembled as `eb 00`, and `jne` back to the entry as `75 f6`, both resolved by `as` with no
relocation. `movq $-1, %rdx` became `48 c7 c2 ff ff ff ff`, and `$81985529216486895` became
`movabsq` (`48 b9 …`).

### 9.3 The linked-image check

`asm_extern_imagecheck <elf> <inventory…>` is an executable of this package. It runs as a build
step wherever the final-image guarantee is claimed: on every test executable and shared library
in CI, and downstream through `lake run asm_extern_imagecheck <target>…`, which builds the named
executables and shared libraries and checks them. A build that did not run it is
*object-checked* (§1), and the manual says so. Inputs are the ELF, the inventories and evidence
files of every library linked in (§8.3), and the link map (`-Wl,-Map`, which the script adds).
For each routine `S` that is defined in the image:
- **Provenance.** The link map shows that `S` (its `.text.S` section) came from the facet's
  object for the module that owns `S` in the inventories, and it says which archive members and
  sections were retained. A routine whose section was garbage-collected is not defined in the
  image, and then must not be referenced either.
- **Symbol.** `.symtab` has exactly one definition of `S`: `STT_FUNC`, `STB_LOCAL` (the linker
  turns a hidden global into a local symbol), with the size from the evidence file. `.dynsym`
  has no entry for `S`, defined or undefined.
- **Bytes.** The interval `[S, S + size)` lies entirely inside one `PT_LOAD` segment's
  file-backed part (`p_offset … p_offset + p_filesz`) with `PF_X` set and `PF_W` clear. Mapped
  through that segment, its bytes equal the evidence file's section bytes, which are
  relocation-free in `int-v1`.
- **Loader writes.** Dynamic relocations are read through `PT_DYNAMIC` (`DT_RELA`/`DT_RELASZ`,
  `DT_JMPREL`/`DT_PLTRELSZ`), not by section name. No relocation's *write span*
  (`[r_offset, r_offset + width(type))`) overlaps `[S, S + size)`. An unknown relocation type, a
  `DT_REL` table, `DT_RELR` (packed relative relocations, which GNU `ld -z pack-relative-relocs`
  produces) or `DT_TEXTREL` is rejected as unsupported in milestone 1, rather than skipped.
- **Binding.** No dynamic relocation of any type (`JUMP_SLOT`, `GLOB_DAT`, `64`, …) names `S`.

And for the image as a whole: every `asm_extern_*` symbol that the image defines or references,
in `.symtab` or `.dynsym`, is in the inventories, and none is undefined (§9.4).

What it cannot see is listed in the manual: whether a caller's *code* passes the right registers
(that is the C compiler and §3.4, B7), and whether the loader maps the bytes as the file says.

### 9.4 Binding, and what is diagnosed

The milestone-1 guarantee covers calls whose definition binds locally in the same final ELF
component (§1). `.hidden` gives that for executables, shared libraries and static links: every
reference from an object of the same link resolves to the one definition, and the symbol is not
exported, so nothing outside can interpose on it or reach it by name. What is outside, and how it
fails:
- **Another component.** A shared library or executable that references `asm_extern_S` without
  linking the defining object has an undefined `S`. The image check rejects it:
  "imagecheck: `libB.so` references `asm_extern_S` from another component; calls across shared
  libraries are not covered (link the defining library's objects into this component)". At
  runtime, without the image check, the call fails to resolve, or binds to whatever else defines
  that name, which is exactly the case the guarantee excludes. The dynlibs of precompiled
  modules (`precompileModules`) are such components.
- **Address taken / indirect call.** Lean's C calls an extern directly. The facet checks the
  module's compiled C object (`.c.o`): every relocation against `S` is `R_X86_64_PLT32` or
  `R_X86_64_PC32` (a direct `call` or `jmp`). Anything else (`GOTPCREL*` from `-fno-plt`, an
  absolute address) is an error. That also covers the GOT call form.
- **The interpreter.** `#eval` of a declaration that calls `foo` has no native implementation for
  the hidden symbol and fails with Lean's "could not find native implementation" error.

Fixtures *(build)*:
- a provider shared library with a routine and its Lean callers, and a consumer executable that
  defines a competing `asm_extern_S` of its own. The provider's internal calls still run the
  checked routine (asserted by output), and the image check passes for the provider;
- a consumer that calls the provider's `asm_extern_S` through the PLT, and one built with
  `-fno-plt` (a `GLOB_DAT` GOT call). Both are rejected by the image check, and the `-fno-plt`
  caller object is also rejected by the relocation check;
- a static link of two modules from different packages: accepted.

### 9.5 CET

`-mx86-used-note=no` controls the `ISA_1_USED` and `FEATURE_2_USED` properties only.
`GNU_PROPERTY_X86_FEATURE_1_AND` (IBT, SHSTK) is a separate property, and GNU `ld -z ibt` /
`-z shstk` can set it on the output regardless of the inputs. Policy:
- **SHSTK.** An `int-v1` routine returns with a single `ret` to the address its caller pushed
  (§7), which is the shadow-stack requirement, given a valid incoming shadow-stack entry (B2).
  Once §7's first-return composition is proved (milestone 1c), the emitter adds a
  `.note.gnu.property` with `FEATURE_1_AND = SHSTK` to every routine object, *and to the empty
  object* of a module with no routines (an input without the note clears the property of the
  whole link). The object check then requires exactly that note, byte for byte. `ld -r`
  aggregation keeps it, which a fixture checks. Until then, linking any facet object clears
  SHSTK from the output, which is safe.
- **IBT.** Out of the milestone-1 guarantee. Routines have no `endbr64`. Under §9.4, a routine is
  only entered by a direct `call` or `jmp` from the same component, which IBT does not check, and
  address-taken or cross-component entry is rejected. The image check reports an output marked
  IBT (for example by `-z ibt`) as "IBT-marked image: asm_extern routines are entered only
  directly; indirect entry is not supported".
- Tests link with the default `ld` settings and with `-z shstk` and `-z ibt` forced, and check the
  output's properties in each case.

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

- Arity at least 1. A nullary extern is declared as a C *variable* (`extern uint64_t S;`), not a
  function (`EmitC.lean:495-498`), so a call would read the routine's first bytes as data.
- At most 6 INTEGER arguments (`rdi, rsi, rdx, rcx, r8, r9`) and 0 SSE arguments in `int-v1`.
  Milestone 5 allows up to 8 SSE arguments, counted independently.
- The result is INTEGER, in `rax`.
- Non-polymorphic. No dependent arrows. The type is matched after `whnfR` (so reducible aliases
  are fine).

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

---

## 11. Facet hardening and `include_asm`

**Facet order.** For a library:
1. Check the supported configuration (§3.4) **first**, before reading anything, and fail on
   anything else: "asm_extern: target `T` is not supported (x86-64 Linux LP64 SysV, C backend
   only)".
2. Fetch the exact `.olean` parts (§8.2) and run the reader: manifests, certificates, the
   correspondence checks (§8.3), the final signatures (§10, part 2), the inventory and evidence.
3. For each routine: check `inputs` (below), write `S.s` from `source`, assemble (§9.1), run the
   object check on the certified literal (§9.2), check the C prototype and the caller relocations
   (§10, part 3; §9.4).
4. `ld -r -o asm_extern.o S₁.o …`. A module with no routines produces an empty object with only
   `.note.GNU-stack` (and, after §9.5, the SHSTK note).
5. Record the inventory and evidence files as outputs.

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

**`include_asm`.**
- It no longer calls `stripDirectives`. It parses the file with an explicit directive table:
  - **dropped, outside the routine only** (before the entry label): `.text`, `.globl S`,
    `.type S,@function`, `.p2align`/`.align`/`.balign` (the emitter sets the alignment), `.file`,
    `.ident`, `.section .note.GNU-stack…`;
  - **dropped anywhere**: `.cfi_*` (we emit no unwind tables), and `.size S, …` at the end;
  - **an error anywhere else**: any alignment directive after the entry label, data directives
    (`.byte`, `.long`, `.quad`, … until milestone 5), `.section` other than the above, `.org`,
    `.fill`, `.skip`, `.set`, `.equ`, macros, and every directive not in the table.
- Files may end in `.s` or `.S` (the repository's own test uses `Max.S`). There is no
  preprocessor either way.
- The manifest's `inputs` records the owning package and module, the path relative to the
  package, and the SHA-256 of the bytes actually parsed.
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

  Editing a `.s` file then rebuilds the library's modules. That is coarse, but correct (Q8).
- **Guard.** The facet's object job is built with `buildFileAfterDep … (extraDepTrace := …)`, and
  the extra trace is the hash of the *current* contents of every recorded input. Lake computes
  `extraDepTrace` before deciding whether the existing object is up to date
  (`Build/Common.lean:779-786`), so the guard runs on a cache hit too. If an input's current hash
  differs from the manifest's: "asm_extern: `MyLib/double.s` changed since `MyLib.Double` was
  elaborated (sha256 a1b2… recorded, now c3d4…). Add the directory to the library's `needs`
  (see the manual)." A stale `.olean` is never linked silently. It would also be *sound* to link
  it, since the object comes from the certified literal, but the edit would be ignored.

---

## 12. The attribute, in order

`@[asm_extern spec] def foo := P`, at `afterTypeChecking`, `global` only:

1. `spec` exists, has no universe parameters, and its type is a proposition of the form
   `AsmExternal.Implements prog entry f stack` (after `instantiateMVars`, `consumeMData`).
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
6. **Overrides.** No `@[implemented_by]`, `@[extern]` or `@[export]` on `foo` or `P`, and no
   `@[csimp]` lemma whose left-hand side is `foo` or `P`. Lean permits these replacements without
   an equivalence proof (`Compiler/ImplementedByAttr.lean:40-43`), and the LCNF simplifier
   rewrites call sites with them (`LCNF/Simp/SimpValue.lean:55-64`). The early override walk of
   §5.1 also runs over `P`'s compiled dependency closure (outside `Init`, `Std`, `Lean`), and
   reports what it finds. The difftest additionally checks, as PLAN.md requires, that its call to
   `P` does not resolve to `S`.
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
| 1a | impossible stack reservation | `theorem s : ImplementsWith (2^64) p "f" f` (provable vacuously; the fixture proves it, by unsatisfiability of `Call`), then `@[asm_extern s]` | `asm_extern: `s` must state `AsmExternal.Implements prog entry f (stack := d)`, but its type is …ImplementsWith…` |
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
| 4d | an override on the reference | `@[implemented_by Q] def P …`, or a `@[csimp]` lemma `P = Q` | `asm_extern: the prototype `P` has a compiler override (`@[implemented_by Q]`); the difftest would run `Q`, not `P`` |
| 4e | | *(build)* 4d with the check disabled; the difftest calls `P` natively | the difftest reports a mismatch between `S` and the compiled prototype |
| 5 | a computed program | built by structural recursion | accepted. `#check foo._asm_verified` prints the canonical literal |
| 6a | an opaque program | `opaque p : Program := q` | `asm_extern: could not check that `p` equals its evaluated value: the kernel cannot unfold `p` (it is opaque). Define the program with `def`.` |
| 6b | | `partial def p : Program` | as 6a, "(it is `partial`)" |
| 7 | a nullary extern | `@[asm_extern s] def c : UInt64 := c_prototype` | `asm_extern: `c` takes no arguments. Nullary functions are not supported: Lean's C backend declares a nullary extern as a variable, not a function.` |
| 8a | lowered-signature mismatch, `compiler.ignoreBorrowAnnotation` | `set_option compiler.ignoreBorrowAnnotation true in @[asm_extern s] def foo (x : @& UInt64) …` | `asm_extern: the compiler will pass parameter `x` of `foo` as owned (`compiler.ignoreBorrowAnnotation` is set), but its type marks it borrowed (`@&`)` |
| 8b | lowered-signature mismatch, final | *(build)* `set_option asm_extern.testing.perturbSignature true` records a wrong expected signature | reader: `asm_extern: the final signature of `foo` is `(UInt64, borrowed) → UInt64`, but the manifest expects …` |
| 8c | | *(build)* `set_option asm_extern.testing.perturbPrototype true` records a wrong `cPrototype` | facet: `asm_extern: the C prototype of `asm_extern_foo` in Foo.c is `uint32_t asm_extern_foo(uint64_t, uint8_t, uint8_t);`, but the manifest expects `…`` |
| 9a | a `.s`-only edit on an incremental build | *(build)* with `needs`: build, run, edit only `f.s` (a different instruction sequence, its proof of the same prototype still holds), rebuild, run | the module is re-elaborated; the certified literal and the object bytes change; the executable's output is the **same** (both versions compute the prototype) |
| 9b | | *(build)* without `needs`: the same edit | facet, on the cache hit: `asm_extern: `f.s` changed since `M` was elaborated (sha256 … recorded, now …). Add the directory to the library's `needs` (see the manual).` |

The other milestone-1 checks get fixtures too (PLAN.md: "`#guard_msgs` covers every attribute
check"):

| Check | Fixture | Expected |
|---|---|---|
| hard axiom error | a clean spec that uses a small decidable lemma proved by `native_decide` | `asm_extern: `s` depends on the axiom `lemma._native.native_decide.ax_1_1`. Specs may use only `propext`, `Classical.choice` and `Quot.sound` (no `native_decide` or `bv_decide`).` |
| | spec with `sorry` | `asm_extern: `s` depends on `sorry`` |
| | spec is an axiom | `asm_extern: `s` is an axiom` |
| kernel checking | `set_option debug.skipKernelTC true in @[asm_extern s] …` | `asm_extern: kernel checking is disabled (`debug.skipKernelTC`)` |
| | *(build)* a module that adds `s` with kernel checking skipped (a false `Implements` proof), then a clean `@[asm_extern s]` in another module | the attribute accepts (it cannot tell). `lake run asm_extern_replay` fails: `(kernel) declaration type mismatch` in the closure of `foo._asm_verified` |
| instances | a bogus `SysVFn` instance, with a clean spec proof | `asm_extern: the SysVFn instance in `s` is not the canonical one for `UInt64 → UInt64`` |
| subset | memory operand (`movq (%rdi), %rax`) | `asm_extern: directive 1 (`movq (%rdi), %rax`) is outside the integer profile: memory operands are not allowed (the only memory access is the final `ret`)` |
| | `push`, `pop`, `call`, indirect `jmp`, `movs`, `stos`, `prefetch`, `xchg` | the same form, with reasons from §6.2 |
| | write to `rsp` (`addq $8, %rsp`) | `…: `rsp` may not be written` |
| | `shll %cl, %eax`; `shlq $64, %rax` (masked count 0) | `…: a possibly-zero shift count is not supported at 32 bits` / `…: shift count 64 is 0 after masking` |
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
| | `USize` argument and result with bit 63 set *(build)* | the call returns the expected value |
| correspondence | *(build)* `asm_extern.testing.jointFault`: the attribute changes one operand in both the manifest's `program` and `source` | object check: `instruction 2 decodes as `addq $-4, %rax`, but the certificate has `addq $-5, %rax`` |
| | *(build)* a module where `asm_extern.testing.dropCertificate` omits both `_asm_verified` and `_asm_manifest` but keeps the extern | reader: `asm_extern: `foo` is registered as `asm_extern_foo` but has no certificate` |
| | a hand-written `@[extern "asm_extern_x"]` | reader: `… uses the reserved prefix `asm_extern_` but has no certificate` |
| reader | *(build)* a private attributed declaration | accepted; its certificate and manifest are found in the private part |
| | *(build)* a cache restore missing the module's `.olean.private` | the build fails, naming the module and the missing part |
| object check | *(build)* `set_option asm_extern.testing.emitterFault true` (the emitter prints `addq $-4` for `$-5`) | `asm_extern: object check failed for `asm_extern_foo`: instruction 2 decodes as `addq $-4, %rax`, but the certificate has `addq $-5, %rax`` |
| | *(build)* `addb $255, %al` and `addb $-1, %al`; `movl $-1` and `movl $4294967295`; `shlq $1` | accepted (effective-bits comparison) |
| image check | *(build)* a linked executable whose routine bytes are patched after linking | `imagecheck: bytes of `asm_extern_foo` differ from the checked object at offset 4` |
| | *(build)* a relocation whose write span starts before `S` and overlaps it (constructed ELF) | `imagecheck: the loader writes [S − 4, S + 4) …` |
| | *(build)* link with `-z pack-relative-relocs` | `imagecheck: DT_RELR relocations are not supported` |
| | *(build)* wrong binding: a second object defining `asm_extern_foo` linked ahead of the facet object | `imagecheck: `asm_extern_foo` comes from `other.o`, not from the checked object` (or the linker's duplicate-definition error) |
| binding | *(build)* the provider/consumer fixtures of §9.4 | as described there |
| CET | *(build)* default, `-z shstk` and `-z ibt` links | the output properties as §9.5 says; IBT-marked image reported |
| configuration | *(build)* `backend := .llvm` | `asm_extern: the LLVM backend is not supported (C backend only)` |
| | *(build)* `weakLeancArgs := #["-mabi=ms"]` | `asm_extern: C compiler option `-mabi=ms` is not supported (it changes the calling convention)` |
| | *(build)* a cross-target configuration (`LEAN_CC` targeting `aarch64-linux-gnu`) | `asm_extern: target `aarch64-unknown-linux-gnu` is not supported (x86-64 Linux LP64 SysV, C backend only)` |
| facet | *(build)* private and public declarations, cache hit, transitive import, shared library | build and run, image check passes |
| non-vacuity | every accepted fixture | `Implements.exists_run foo._asm_verified.implements` applies, with `foo._asm_verified.layout` |
| end to end | *(build)* one fixture against this repository's `AsmExternal` module, from the attribute through the image check and replay | passes. This is the check that §16's scratch results carry over |

---

## 14. Trusted-base changes

The rows of PLAN.md's table that milestone 1 makes true, and the rows it adds or removes:

| Row | After milestone 1 |
|---|---|
| ~~`Kraken.X64.toATT`, and compiled code that runs it~~ | removed: `toATT` is not used |
| The Lean kernel | checks every generated declaration (forced, §5.1), and replays each certificate's closure in a fresh environment for replay-checked builds (§5.5) |
| Provenance of `.olean` files, native plugins and compiler extensions | **new.** For object- and image-checked builds: every contributing `.olean` was produced by an unmodified Lean with kernel checking on, and no plugin, `--load-dynlib` library or compiler extension loaded during elaboration altered the environment or the elaborator. Replay removes the first part for the certificates' closures. It does not remove the second, insofar as it could change what the reader reads |
| Process integrity during `evalExpr` | **new.** Compiled code that the freeze evaluates (§5.1, step 2) does not corrupt the elaborating process. A wrong *value* is caught by the kernel; a corrupted process could do anything, and replay is what checks the stored result |
| Compiled code of Init, Std, Lean and Kraken | only evaluates `prog` once. The kernel checks `prog = literal`, so a wrong value fails the build |
| Our emitter and GNU `as` agree with Kraken's reading | the emitter covers only §6.2. The object check decodes with LLVM and compares the comparison representation of §9.2 with the certified literal. The representation's immediate rule is proved against Kraken (`imm_interp_congr`) |
| The assembler, linker and loader place code as laid out | one section per routine, hidden binding, the image check (§9.3, §9.4) |
| Our own checkers | the attribute, `Freeze.lean`'s `unreifyProgram`, the facet, `asm_extern_read` (its certificate-type reconstruction and decoding), `asm_extern_objcheck`, `asm_extern_imagecheck`, `asm_extern_replay`. The subset check is *not* in this row: it is kernel-checked, and its meaning is tied to Kraken by §7's lemmas |
| LLVM's decoder and the ISA documentation agree with hardware for the admitted rows | the per-row citations of §6.2 |
| A real call meets `SysV.Call` | B1–B12 of §3.3, within the supported configuration of §3.4 |
| The stack budget `d ≤ 128` lies in the red zone | B4a, B4b |
| The supported CPU profile | x86-64-v1, the matrix of §6.2 |

---

## 15. Open questions

The first review answered the previous revision's Q1–Q15. Their resolutions are folded into the
sections above: Q1/Q2 (inventory, storage) in §8.2–8.3; Q3 (region lifetime) in §8.2; Q4/Q5
(signature) in §10; Q6 (visibility) in §9.1 and §9.4; Q7 (CET) in §9.5; Q9 (`USize`) in §2.4;
Q10 and Q12 (module system, recursion) in §5.3; Q11 (access lemmas) in §7; Q14 (frame) in §3.1;
Q15 (Kraken's flag modelling) in §6.2. What remains open:

- **Q8 (tracking granularity).** `needs := #[input_dir]` rebuilds every module of the library
  when any `.s` file changes. The review found no per-module mechanism in rc2's setup path. Keep
  this for milestone 1, and revisit if Lake gains one.
- **Q13 (`as` acceptance vs. `immFits`).** The immediate ranges are what the encodings allow, and
  the effective-bits comparison makes the two spellings of an 8-, 16- or 32-bit immediate
  equivalent. If GNU `as` accepts less than `immFits` somewhere, the build fails closed. Tighten
  a range only when a measured assembler restriction requires it.
- **Q16 (32-bit zero-count shifts).** Is the zero-extension of a 32-bit destination on a
  masked-zero count architecturally specified? If a citation settles it in Kraken's favour,
  `%cl` counts at 32 bits return to `int-v1`.
- **Q17 (`xchg`).** Return `xchg` once Kraken has an operand-order lemma, with equal registers
  excluded.
- **Q18 (independent kernel).** Should `asm_extern_replay` also run `lean4lean` (shipped with
  rc2) on the closure?
- **Q19 (reader cost).** The reader imports each library's module closure once per build of that
  library. For a large library this costs about one full import. Acceptable for milestone 1?

---

## 16. What was elaborated and measured

All against Lean `v4.37.0-rc2` and Kraken `75260379d`, in a scratch Lake project that imports
the predecessor package `AsmExtern` (§ Sources), not this repository's `AsmExternal`. The end-to-end
fixture of §13 is what checks the results below against the real module, and the full freeze is
not "elaborated" until it passes.

| Item | Status |
|---|---|
| `maxStack`, `ImplementsWith`, `Implements`, `Implements.intro`, the two named-argument `example`s (§2.1) | elaborated |
| `usize_toUInt64_surj`, `usize_toUInt64_inj` (§2.4) | elaborated and proved |
| `entryState`, `call_satisfiable` (§3.1), `Implements.exists_run` (§3.2) | elaborated and proved |
| `call_satisfiable_frame` (§3.1), in the strengthened form | statement elaborated (`sorry`) |
| `unitLayout`, `Directive.isData`, `size_unitLayout_le`, `mkLayout`, `Closed`, the `dup` lemma (§4) | elaborated and proved. Layout for 502 directives: 58 ms; direct `decide` on `size`: 16 s |
| `Certified` (§5.1), with a corollary giving `exists_run` from its fields | elaborated and proved |
| freeze prototype (§5): `evalExpr`, reification via Kraken's derived `ToExpr` with the `Int64` numerals rewritten to the canonical form, `addDecl` of `prog = lit` with `Elab.async := false`. It checks `prog = lit` only, **without** the `entry = elit` conjunct, and is not the hand-written reifier | elaborated. 7 directives: 1 ms; 502 directives: 25 ms. `#print axioms`: none. Opaque and `implemented_by` cases rejected by the kernel (by calling the command directly, not through the attribute); structural recursion accepted; `termination_by n` accepted (2 ms); lexicographic measure rejected |
| `debug.skipKernelTC`: a false theorem added with checking skipped, reported axiom-free; rejected by `leanchecker` and by a closure replay script (§5.5) | observed. Closure of a frozen theorem: 556 constants, about 4 s including the import |
| `IntProfile` (§6.1) and its three fixtures | elaborated, for the previous revision's `count` and widthless rules. `admits` on 502 directives by `decide +kernel`: 366–445 ms |
| Kraken's parser gives `cld`, `nop`, `jmp`, `jcc`, `ret` the width `W64` | observed |
| `NoData`, `Leaves`, `tree`, `Quiet`, `QuietK`, `rsp_set`, the `Quiet` lemmas listed in §7, `ret_step`, `QuietK` for `lea`/`add`/`jcc`, `directives_noData` (§7) | elaborated and proved (no `sorry`) |
| `div`/`idiv`, `shld`/`shrd`, `btc` quiet lemmas; the rest of §7's "what remains" | not done |
| `imm_interp_congr` (§9.2) | elaborated and proved |
| assembler/decoder aliases of §9.2's table; `xchgl` operand order | observed (`as` 2.41, `llvm-objdump` 15) |
| manifest as a declaration in a `module`, read back from all three parts without a cast; a private declaration's manifest name is `_private.<M>.0.<X>._asm_manifest`, only in `.olean.private` | observed |
| reader-process prototype (§8.2): `importModules` finds private manifests, enumerates extern registrations with `getExternNameFor`, reads `getImpureSignature?`; a missing `.olean.private` or `.olean.server` fails the import | observed |
| scalar `@&` gives `borrow = true`, and `false` under `ignoreBorrowAnnotation` (§10) | observed (final impure signature) |
| `compileDecls` inside an attribute panics at `.olean` write; C prototype lines (§10) | observed |
| `as --64 -mx86-used-note=no`, `llvm-objdump -d -r`, `llvm-readobj --elf-output-style=JSON` on a sample routine (§9) | observed |
| GNU `ld` 2.41 accepts `-z pack-relative-relocs`, `-z ibt`, `-z shstk` | observed |
| a `.hidden` routine linked into a shared library with a `-fPIC` C caller: `.symtab` has it as `STB_LOCAL`, `.dynsym` has no entry, no dynamic relocation names it, and the caller object's relocation is `R_X86_64_PLT32`; `leanc -dumpmachine` prints `x86_64-unknown-linux-gnu` | observed (GNU `ld` 2.41) |

Not elaborated: the hand-written `reifyProgram`/`unreifyProgram` (§5.2), the emitter (§9.1),
the reader, object and image checks as executables (§8.2–9.3), the facet changes (§11), the
configuration checks (§3.4) and the attribute (§12).

---

## 17. Splitting milestone 1

This is too much for one PR, and some parts can only be built once others exist. Proposed order;
each PR keeps CI green and lands with its own fixtures. The milestone's guarantee (§1) is claimed
only after 1f.

| PR | Content | Depends on |
|---|---|---|
| **1a. Statement** | `maxStack`, `ImplementsWith`, `Implements` with the stack conjunct; `USize` with its round-trip lemmas; `call_satisfiable`, `call_satisfiable_frame`, `exists_run`; `unitLayout`, `size_unitLayout_le`, `mkLayout`; `Certified`; port of existing proofs; fixtures 1a–1d, 2a | — |
| **1b. Freeze and certificate** | the hand-written reifier and decoder (§5.2) with the round-trip test; `_asm_frozen`, `_asm_subset`, `_asm_layout`, `_asm_verified` with forced kernel checking; the axiom audit on the certificate; the `IntProfile` subset (§6) with its fixtures; the freeze unit tests (§5.6); `asm_extern_replay` and its CI job. The emitter stays as it is | 1a |
| **1c. Access proofs** | every `QuietK` lemma, the continuation form of `ret_step`, the dispatcher, composition through `Executable.step` and the induction to the first `ret` (§7); the SHSTK property note follows from it (§9.5) | 1a, 1b (the subset) |
| **1d. Emitter and object check** | `Emit.lean` with `.hidden` and `.L` labels; `asm_extern_objcheck` with the comparison representation and the physical layout; `imm_interp_congr`; the emitter and joint-fault fixtures | 1b |
| **1e. Reader, facet, signatures, configuration** | `asm_extern_read` (§8.2–8.3) replacing the cast; exact artifact fetching; the inventory and evidence outputs; the signature checks (§10, all three parts); the configuration checks (§3.4); `include_asm`'s directive table, `inputs`, `extraDepTrace` and the `needs` setup (§11); fixtures 7, 8a–8c, 9a–9b and the correspondence, reader and configuration rows | 1b, 1d |
| **1f. Image, binding, CET** | `asm_extern_imagecheck` and `lake run asm_extern_imagecheck`; the caller-relocation check; the provider/consumer, CET and image fixtures; the end-to-end fixture; the manual's account of the three build levels | 1c (for the SHSTK note), 1e |
