<!-- Copyright (c) 2026 Lean FRO, LLC. Released under Apache 2.0 license as described in the file LICENSE. -->

# Milestone 1 design note: soundness closure

Status: draft, for the milestone-1 design gate (PLAN.md, *Process → Design gates*). Nothing here is
implemented yet. Once the adversarial review's findings are resolved, this note is the
specification that the milestone-1 PRs implement.

Scope: the **integer profile** only. Its arguments and results are `UInt8`, `UInt16`, `UInt32`,
`UInt64`, `Bool` and `USize`, all in general-purpose registers. Its routines are leaf routines with
no memory operands. Floats (milestone 5) and borrowed objects (milestone 8) change this note
where marked, and get their own design notes.

Sources. Line numbers refer to:
- this repository at `8cc9d42` (`main` after milestone 0);
- Kraken at the pinned commit `75260379d` (`kim-em:bump/v4.37.0-rc2`);
- Lean `v4.37.0-rc2` (`src/lean/...`).

Snippets marked **[elaborated]** were type-checked against Lean `v4.37.0-rc2`, Kraken `75260379d`
and the milestone-0 library, in a scratch Lake project that is not part of this PR (§16 lists
what was checked and what was measured). Snippets marked **[statement]** were elaborated with
`sorry` proofs. Unmarked snippets are specifications that have not been elaborated.

---

## 1. What milestone 1 closes

| Hole in milestone 0 | Where | Closed by |
|---|---|---|
| `Implements` is `∃ d, …`, with no bound on `d`. A `d` near `2^64` makes the reservation overlap the return slot, so the precondition is unsatisfiable and any program "implements" anything | `AsmExternal/Spec.lean:76-85` | §2: `d` is a named argument with `d ≤ 128` inside the statement. §3: a satisfiability lemma |
| `∀ [WellFormedLayout prog]` is vacuous when `prog` has duplicate labels (no such instance exists) | `Spec.lean:78`, Kraken `Layout.lean:104-106` | §4: the attribute constructs the layout in the kernel |
| The linked text is `toATT prog`, computed by compiled code | `AsmExternal/Attr.lean:162-163` | §5: the freeze, a kernel-checked `prog = literal`, with emission from the literal only |
| `toATT` prints `.align` (from `nopalign`), `nop n`, raw label names as global symbols, and `.set sym, entry` | Kraken `X64/PrintATT.lean:131-139`; `Attr.lean:112-121` | §6: the subset. §9: our own emitter with `.L` labels |
| Non-standard axioms only warn | `Attr.lean:150-157` | §12: a hard error |
| No arity-0 check (the C backend declares a nullary extern as a variable) | `Attr.lean:139-141`; Lean `Compiler/LCNF/EmitC.lean:495-498` | §10 |
| No check of the compiler's lowered signature | — | §10 |
| The facet casts erased entries with `unsafeCast`, treats a missing extension as "no entries", and exits early before the target check | `lakefile.lean:43-45, 57-62` | §8, §11 |
| `include_asm` silently drops every line that starts with `.` and has no `:`, including alignment and data directives | `AsmExternal/Include.lean:36`, Kraken `Parser.lean:84-87` | §11 |
| `include_asm` files are not tracked by Lake | `Include.lean` | §11 |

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

The attribute additionally requires the `stack` argument of the spec's type to be a numeral, a raw
literal or `OfNat.ofNat Nat n _` after `instantiateMVars`. It records that number in the manifest,
and `#asm_extern_info` reports it.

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

Three consequences matter for soundness:
- A load or store that Kraken cannot satisfy from `t.dmem` is a `nonmem_load`/`nonmem_store`
  effect. `Effects.All` maps those to `False` (`OmniSemantics.lean:80-81`). Since `R` ranges over
  every predicate, including `emp`, a proof cannot depend on memory outside the return slot and
  the reservation. §7 makes this syntactic for the integer profile.
- `#DE` (`divide_error`), `#GP` and `unimplemented` are also `False`, so a proof rules them out.
  This includes reaching a data directive or the end of the program
  (`X64/Semantics.lean:964-974`).
- MXCSR and the x87 control word are not part of Kraken's `MachineData`
  (`X64/Semantics.lean:220-226`), so `Ret` says nothing about them. The integer profile preserves
  them syntactically (§6: no admitted instruction writes either), which is a CPU fact in the
  trusted base (§3.3, B8).

### 2.3 The shape of a proof is unchanged

Existing proofs move from `Implements.intro d h spec` to `Implements.intro (stack := d)` with the
same `spec` argument. The `∃ h` moves inside `ImplementsWith`, so that `ImplementsWith` no longer takes the
membership proof as an argument. `asm_vcgen` (milestone 3) reads `stack` from the goal.

### 2.4 `USize`

`USize.toBitVec : BitVec System.Platform.numBits` is not definitionally 64 bits wide. We encode
`USize` through its zero extension:

```lean
instance instSysVScalarUSize : SysVScalar USize := ⟨64, fun u => u.toUInt64.toBitVec⟩
```

The kernel cannot reduce `numBits`, so a proof about `USize` must hold for both possible values,
in particular for 64, which is what x86-64 has. On a 64-bit platform `toUInt64` is a bijection,
so the argument hypothesis `Holds a x` pins down `x`. Open question Q9 asks the reviewer to
confirm this reasoning.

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

The same argument with an arbitrary frame gives the stronger, more informative version, which
milestone 1 also proves:

```lean
/-- [statement] Satisfiability for every frame that can be placed away from the stack. -/
theorem call_satisfiable_frame (d : Nat) (hd : d ≤ maxStack) (ra : Int64)
    (R : Mem 64 → Prop) (m : Mem 64) (hR : R m) (rsp : BitVec 64)
    (halign : rsp.toNat % 16 = 8) (hlo : d ≤ rsp.toNat) (hhi : rsp.toNat + 8 ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, a ∈ m → a.toNat < rsp.toNat - d ∨ rsp.toNat + 8 ≤ a.toNat) :
    ∃ t : MachineData, t.regs.rsp.toBitVec = rsp ∧ SysV.Call d R ra t
```

### 3.2 Non-vacuity, assembled [elaborated, proved]

Together with the layout that the attribute constructs (§4), this shows that `Implements` is a
statement about at least one real execution:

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

For example, `Implements` cannot hold for `loop: jmp loop; ret`, and a fixture checks that the
attribute's generated `foo._asm_layout` (§4) makes `Implements.exists_run` applicable to every
accepted declaration.

### 3.3 The bridge: what we trust about a real call

`Implements` speaks about every state satisfying `SysV.Call`. That a call from Lean-compiled code
produces such a state, and that the caller is satisfied by `SysV.Ret`, is the trusted-base row
"A real call meets `SysV.Call`". These are the facts it consists of. The manual lists them with
the same numbers.

| # | Fact | Source |
|---|---|---|
| B1 | On entry, `(rsp + 8) % 16 = 0` | psABI §3.2.2. Lean's C is compiled by a psABI-conforming C compiler, and the runtime's thread stacks are aligned |
| B2 | On entry, the 8 bytes at `rsp` hold the return address `ra`, and transferring control to `ra` with `rsp` incremented by 8 resumes the caller | the `call` instruction, issued by the C compiler for a direct call to an `extern` function (`EmitC.lean:640-663`) |
| B3 | On entry, DF is clear, and the caller expects it clear on return | psABI §3.2.1, *Registers* ("The direction flag DF … must be clear … on function entry and return") |
| B4 | `[rsp − 128, rsp)` is mapped, writable memory of the current thread's stack. While the routine runs, nothing else reads or writes it: signal handlers skip it (psABI §3.2.2, red zone), other threads do not touch another thread's stack, and the caller does not keep live data below its own `rsp` across a `call` | psABI red zone. A caller's red zone is dead at a call, since the callee may clobber it |
| B5 | The 8-byte return slot is mapped and readable (the caller just wrote it) | B2 |
| B6 | The routine's code is mapped executable and is not modified during the call | the loader, W^X |
| B7 | The argument registers hold the Lean C representation of each argument in their low bits (`uint8_t` for `Bool`/`UInt8`, …, `size_t` for `USize`). Nothing is assumed about the upper bits | Lean's C ABI (`EmitC.lean:490-512`) and the psABI scalar classification. Clang's unwritten extension of narrow arguments to 32 bits is *not* assumed |
| B8 | The caller expects `rbx, rbp, r12–r15`, `rsp`, DF, the MXCSR control bits and the x87 control word preserved, and nothing else. The integer profile contains no instruction that writes MXCSR or the x87 control word | psABI §3.2.1, *Register usage* figure. CPU documentation for the admitted instructions (§6) |
| B9 | A result is read from the low bits of `rax` that its C type covers (8 bits for `uint8_t`, …) | psABI. For `Bool`, Lean's C reads a `uint8_t` that is 0 or 1, which is `Holds` for `Bool` |
| B10 | Execution is single-threaded with respect to the routine's own state: no other agent changes its registers. Signal handlers restore every register and flag they change | the kernel's signal delivery and `sigreturn` |

What the row does *not* need: anything about memory outside the return slot and the
reservation (the integer profile never touches it, §7), or anything about the caller's frame.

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

**Construction.** The attribute adds a kernel-checked instance for the *frozen literal* `lit`
(§5). The layout's start and instruction sizes are irrelevant: `Implements` quantifies over all of
them, and the real placement is one of them. So we take the simplest layout [elaborated]:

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
foo._asm_layout : WellFormedLayout lit :=
  mkLayout lit (of_decide_eq_true (Eq.refl true)) (of_decide_eq_true (Eq.refl true))
    (of_decide_eq_true (Eq.refl true))
```

with the kernel evaluating the three `decide`s. No elaborator `whnf`, and no `Lean.ofReduceBool`.

Two measured details:
- Deciding `Program.size p < 2^64` directly is quadratic. `Program.size` sums `Layout.size i`,
  and each `Layout.size i` indexes the list with `p[i]?`. On 502 directives it took 16 s in the
  kernel. With `size_unitLayout_le`, the three checks together take 58 ms.
- Milestone 5 adds constants (`byteArray` after the code). `size_unitLayout_le` then becomes
  `size ≤ length + data bytes`, and the program-length bound becomes a bound on that sum.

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
transported to (§5, `foo._asm_verified`). If `lit` has a duplicate label or more than `2^64`
bytes, `foo._asm_layout` cannot be built and the attribute fails with "the program has no
well-formed layout". If it is built, it is a witness for the instance quantifier, so with §3.2 the
spec is about a real execution.

---

## 5. The freeze

### 5.1 Pipeline

Given `spec : Implements prog entry f d`, after the type checks of §12:

1. **Early check (friendly, not trusted).** Find any constant reachable from `prog` and `entry`
   outside `Init`, `Std`, `Lean` and `Kraken` that has `@[implemented_by]`, `@[extern]` or is
   `opaque`/`partial`. Report it. This is today's `findOverride?` (`Attr.lean:71-81`), extended
   to `opaque` and `partial`.
2. **Evaluate once.** `v ← evalExpr Program prog` and `e ← evalExpr String entry`. Compiled code is
   trusted only to terminate. If it is wrong, step 4 fails. A noncomputable `prog` is an error
   ("must be computable").
3. **Reify.** `lit := reifyProgram v` and `elit := mkStrLit e`, following the grammar of §5.2.
   Check the resource budget (§5.4).
4. **Kernel equality.** Add

   ```lean
   theorem foo._asm_frozen : prog = lit ∧ entry = elit := ⟨Eq.refl lit, Eq.refl elit⟩
   ```

   with `Elab.async := false` and the budget's `maxHeartbeats`/`maxRecDepth`. The kernel accepts
   it only if `prog` and `lit` are definitionally equal, by unfolding `prog`. No `Decidable`
   instance and no native reduction are involved, so `#print axioms foo._asm_frozen` is empty
   [elaborated].

   `Elab.async` defaults to `true` on the command line and in the server (`CoreM.lean:35-41`).
   With it, `addDecl` defers kernel checking to a task (`AddDecl.lean:186-191`), and the error
   would surface after the attribute had already recorded the manifest. We force synchronous
   checking, so a failed check stops the attribute.
5. **Subset, layout and transported spec.** Add (each kernel-checked):

   ```lean
   theorem foo._asm_subset : IntProfile.admits lit elit = true := Eq.refl true
   def     foo._asm_layout : WellFormedLayout lit := mkLayout lit …            -- §4
   theorem foo._asm_verified : AsmExternal.Implements lit elit foo d :=
     foo._asm_frozen.1 ▸ foo._asm_frozen.2 ▸ spec      -- sketch; the kernel also checks f ≡ foo
   ```

   `foo._asm_verified` is *the* statement the build stands on. It mentions only the literal,
   `foo` and the numeral `d`. Tools that need "the theorem about what was linked"
   (`#asm_extern_info`, external checkers) refer to it.
6. **Decode the literal, not the value.** `w ← unreifyProgram lit`, a pattern match over the
   grammar that fails on anything outside it. Then a sanity check `w == v` (`DecidableEq Program`).
   Everything after this point (emitter, manifest) uses `w`, which is the checked literal read
   back syntactically. So `reifyProgram` can be wrong without changing what is linked. A wrong
   reification either fails the kernel check or fails `w == v`.
7. **Record.** Emit the source from `w` (§9.1), build the manifest (§8), set
   `@[extern "asm_extern_<mangled foo>"]`.

A compiler override anywhere in `prog`'s dependencies can at worst make step 4 (or step 1) fail.
It cannot change `w`, which is the only input to emission.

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
a constructor, both functions fail to compile until it is handled (no wildcard clauses).

### 5.3 What the kernel check rules out, and what it does not

- `@[implemented_by evil] def prog := good`. The value is `evil`'s, the kernel unfolds `good`,
  and the check fails [elaborated: "(kernel) declaration type mismatch"].
- `opaque prog : Program := q`. The compiled code returns `q`, but the kernel cannot unfold
  `prog`, so the check fails even though the value is "right" [elaborated]. `partial def`
  compiles to an `opaque` with an `implemented_by`, and behaves the same.
- A program computed by structural recursion is accepted [elaborated: a 502-directive program
  built by `body : Nat → Program`]. A program defined by well-founded recursion may or may not
  reduce in the kernel. Either outcome is sound. Q12 asks for a fixture that pins the behaviour.
- Under the module system, a `prog` imported from another module is unfoldable only if its body
  is exported (`@[expose]`, or `import all`). Otherwise the check fails with a hint (Q10).
- Not ruled out, and not needed: that `evalExpr` produced `v` honestly. `v` only matters through
  `lit`, and `lit` only matters after the kernel accepts `prog = lit`.

### 5.4 Resource budget

- At most 16384 directives in `v`, checked before reification.
- The kernel check of `foo._asm_frozen`, `foo._asm_subset` and `foo._asm_layout` runs with
  `maxHeartbeats := asm_extern.kernelHeartbeats` (default 200000, Lean's unit) and
  `maxRecDepth := 65536`. Exhausting it is an error: "asm_extern: the kernel could not check
  `prog = <literal>` within the budget (`asm_extern.kernelHeartbeats = N`)".
- Measured with the prototype freeze: `prog = lit` for 7 directives took 1 ms, for 502 directives
  25 ms. `IntProfile.admits` on 502 directives took 366–445 ms, the layout 58 ms.

### 5.5 Freeze fixtures

| Fixture | Expected |
|---|---|
| literal `⸨prog| … ⸩` | accepted. `#check foo._asm_frozen` (`#guard_msgs`) shows the canonical literal |
| computed by structural recursion | accepted, with the same literal as the equivalent written-out program |
| `opaque` program | `asm_extern: could not check that `p` equals its evaluated value: the kernel cannot unfold `p` (it is opaque). Define the program with `def`.` |
| `partial def` program | same message, "(it is `partial`)" |
| `@[implemented_by evil]` reachable from `prog` | early: `asm_extern: the program in `s` depends on `prog`, whose compiled code may differ from its definition (`@[implemented_by evil]`)` |
| the same with the early check disabled (`set_option asm_extern.testing.skipOverrideCheck true`) | `asm_extern: the kernel rejected `prog = <literal>`: compiled evaluation of the program disagrees with its definition` |
| `@[extern]` function in `prog`'s computation, early check disabled | same kernel message |
| noncomputable `prog` | `asm_extern: the program `p` is noncomputable; it must be evaluable` |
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

def count : ShiftCountExpr → Bool
  | .cl => true
  | .imm8 (.int64 i) => 0 ≤ i.toInt && i.toInt < 256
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
  | .xchg d s => rmWr d && wr s
  | .lea d a => wr d && (w == .W32 || w == .W64) && leaAddr a
  | .add d s | .adc d s | .sub d s | .sbb d s => rmWr d && src s
  | .cmp a b | .test a b => rmRd a && src b
  | .inc d | .dec d | .neg d => rmWr d
  | .mul s | .imul1 s | .div s | .idiv s => rmRd s
  | .imul none a b => wide w && rmWr a && (match b with | .regOrMem m => rmRd m | .imm _ => false)
  | .imul (some d) a b => wide w && rmWr d && rmRd a && (match b with | .imm c => imm w c | _ => false)
  | .and d s | .or d s | .xor d s => rmWr d && src s
  | .not d => rmWr d
  | .shl d c | .shr d c | .sar d c | .rol d c | .ror d c | .rcl d c | .rcr d c => rmWr d && count c
  | .shld d s c | .shrd d s c => wide w && rmWr d && rd s && count c
  | .bswap d => wr d && (w == .W32 || w == .W64)
  | .btc d s => rmWr d && wide w &&
      (match s with | .regOrMem m => rmRd m | .imm (.int64 i) => 0 ≤ i.toInt && i.toInt < 256 | _ => false)
  | .cld => true
  | .jcc _ _ | .jrcxz _ => true
  | .jmp (.rel (.sub (.label _) .after_current_instruction)) => true
  | .ret => w == .W64
  | .nop 1 => true
  | _ => false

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

Elaborated fixtures: the example program and clang-style output with a trailing `.Lfunc_end0:`
are admitted. A program that jumps to a label after its final `ret` (it falls off the end) is
rejected, and so is a program whose first directive is not the entry label.

### 6.2 Classification of every Kraken constructor

`Operation` (`Kraken/X64/Syntax.lean:184-257`). "reg" means register operands only (no
`RegOrMem.mem`), "imm" means `ConstExpr.int64` in the range of `immFits`, and "no rsp write"
applies to every written register.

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
| `mul`, `imul1` | admitted | reg (implicit `rax`/`rdx`) |
| `mulx` | rejected | BMI2 |
| `imul` | admitted | `w ≥ 16`. Two-operand form reg, reg. Three-operand form reg, reg, imm |
| `div`, `idiv` | admitted | reg. `#DE` is `divide_error`, which is `False` in `Effects.All`, so the proof must exclude it |
| `and`, `or`, `xor` | admitted | reg dst, reg/imm src |
| `shl`, `shr`, `sar`, `rol`, `ror`, `rcl`, `rcr` | admitted | reg, count `%cl` or imm 0–255. Undefined flags are `undefined` in Kraken (`Semantics.lean:642-727`) |
| `shld`, `shrd` | admitted | `w ≥ 16`, reg, reg, count |
| `bswap` | admitted | `w ∈ {32, 64}` (16-bit `bswap` is undefined in the SDM) |
| `tzcnt` | rejected | BMI1. On older CPUs the encoding executes as `bsf`, with different results |
| `lzcnt` | rejected | LZCNT. Executes as `bsr` on older CPUs |
| `popcnt` | rejected | POPCNT, x86-64-v2 |
| `bsf`, `bsr` | rejected | Kraken leaves the destination unchanged for a zero source (`Semantics.lean:754-765`), which the SDM documents as undefined. A proof could rely on behaviour that is not architectural |
| `btc` | admitted | `w ≥ 16`, reg dst, reg or imm8 bit index. Only the register form, which has no memory access |
| `xchg` | admitted | reg, reg (a memory operand would be an implicitly locked access) |
| `rorx`, `shlx`, `shrx`, `sarx` | rejected | BMI2 |
| `cld` | admitted | DF is already clear |
| `std` | rejected | no use without string instructions. Keeps `df = false` syntactic |
| `jcc` | admitted | target is a label of the program |
| `jrcxz` | admitted | 64-bit address size only. rel8 only: an out-of-range target is an assembler error |
| `jmp` | admitted only as `.rel (.sub (.label l) .after_current_instruction)` | indirect forms (`.reg`, `.mem`, other `ConstExpr`) rejected: no indirect branches (IBT unsupported) |
| `call` | rejected | all forms. Leaf routines only (calls need a stack-budget and guard-page story) |
| `ret` | admitted | operation width `W64` only (one canonical form; Kraken ignores the width, `Semantics.lean:828-831`). The routine has no store, so every `ret` returns to `ra` (CET shadow stacks) |
| `nop` | admitted for length 1 only | Kraken's printer renders `nop n` as `nop n` (`PrintATT.lean:137`), which is not a multi-byte NOP |
| `nopalign` | rejected | an alignment directive (`PrintATT.lean:138-139`). GNU `as` fills it with zero or more instructions of its choosing: `.p2align 4` after 4 bytes produced `nopw %cs:(%rax,%rax)` and `nop` |
| `prefetch` | rejected | memory operand |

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
instruction could read them, and executing them is `unimplemented`. Alignment exists only as
`nopalign`, which is rejected. The emitter's own section-start alignment (§9.1) is outside the
routine.

**Control flow.**
- The entry label is the first directive, so the symbol, the layout's start and the routine's
  first byte coincide.
- The last instruction is `ret`. Labels after it are allowed but never referenced.
- No `call`, no indirect `jmp`. Every jump target is a label of the program (closed).
- No written operand is `rsp`, and no admitted instruction changes `rsp` implicitly except `ret`
  (no `push`/`pop`/`call`). So `rsp` is the entry value at every step before a `ret`.
- `ret` may occur more than once (early returns). Each returns to `ra`, because nothing writes
  memory (§7).

**MXCSR, x87, MMX.** No admitted instruction reads or writes MXCSR, the x87 state or MMX
registers. Kraken has no instructions for any of them (`ldmxcsr`, `fninit`, `emms`, …), and
`int-v1` rejects every `AvxOperation`.

**ISA baseline.** Every admitted instruction is in x86-64-v1 (the AMD64 baseline: CMOV, CX8,
FPU, FXSR, MMX, OSFXSR, SCE, SSE, SSE2). `#asm_extern_info` reports the profile. The table above
is the published capability matrix for `int-v1`.

---

## 7. The access rule (integer profile)

**Rule.** No memory operand anywhere. The only data access is the implicit 8-byte read at `rsp`
performed by `ret`.

**Check.** Syntactic, on the literal: `rmRd`/`rmWr`/`src` reject `RegOrMem.mem` everywhere, `lea`
takes an address but does not access it, and the instructions with implicit accesses (`push`,
`pop`, `movs`, `stos`, `call`, `jmp` through memory, `prefetch`) are rejected. This is part of
`IntProfile.admits` and is checked by the kernel.

**Connecting the check to Kraken.** A syntactic rule is only as good as our reading of Kraken's
semantics: that `lea` does not call `MachineData.load`, that a register `cmov` does not either,
and so on. To take that reading out of the trusted base, milestone 1 proves, once, that `admits`
implies the access rule in Kraken's semantics. Effect trees request data accesses through
`require_read_access`/`require_write_access` (`Kraken/Effects.lean:21-45`, called from
`MachineData.load`/`store`, `X64/Semantics.lean:256-290`), so the rule is a property of trees
[statement]:

```lean
namespace IntProfile

/-- Every data-memory span requested in `e`, up to its leaves, satisfies `ok`.
Instruction fetches (`require_exec_access`) are not data accesses. -/
def AccessesIn {Data : Type} (ok : Std.Rco AddressBound → Prop) : Kraken.Effects Data → Prop
  | .require_read_access span k => ok span ∧ AccessesIn ok (k ())
  | .require_write_access span k => ok span ∧ AccessesIn ok (k ())
  | .require_exec_access _ k => AccessesIn ok (k ())
  | @Kraken.Effects.undefined _ α _ k => ∀ v : α, AccessesIn ok (k v)
  | .nonmem_load .. | .nonmem_store .. => False
  | .done _ | .unimplemented _ | .gp_unaligned .. | .divide_error | .unaligned_sp _ => True

/-- The span lies in the 8-byte return-address slot at `rsp` (addresses mod 2^64). -/
def InRetSlot (rsp : UInt64) (span : Std.Rco AddressBound) : Prop :=
  ∀ a : Nat, span.lower.val ≤ a → a < span.upper.val → (a + 2^64 - rsp.toNat) % 2^64 < 8

/-- One step of an admitted program touches data memory only in the return slot. -/
theorem step_accessesIn (p : Program) [WellFormedLayout p] (entry : Kraken.Label)
    (h : admits p entry = true) (st : MachineState) :
    AccessesIn (InRetSlot st.data.regs.rsp) (Executable.step p.toExecutable st .done)

/-- Every successful outcome of `e` satisfies `P` (failures are vacuous). -/
def Leaves {Data : Type} (P : Kraken.MachineState Data → Prop) : Kraken.Effects Data → Prop
  | .done st => P st
  | .require_read_access _ k | .require_write_access _ k | .require_exec_access _ k => Leaves P (k ())
  | @Kraken.Effects.undefined _ α _ k => ∀ v : α, Leaves P (k v)
  | _ => True

def RetAt (p : Program) [Kraken.Layout p] (pc : Int64) : Prop :=
  ∃ k, p.toExecutable.addrOf k = pc ∧ p[k]? = some (.instr (.regular .W64 .W64 .ret))

/-- No admitted step other than a `ret` changes `rsp`. -/
theorem step_rsp (p : Program) [WellFormedLayout p] (entry : Kraken.Label)
    (h : admits p entry = true) (st : MachineState) (hnr : ¬ RetAt p st.pc) :
    Leaves (fun st' => st'.data.regs.rsp = st.data.regs.rsp)
      (Executable.step p.toExecutable st .done)

end IntProfile
```

Together with `SysV.Call` these give the rule along any execution: until the first `ret`, `rsp`
is the entry `rsp` (`step_rsp`, by induction on the steps), and the only data access in the run
is that `ret`'s read of `[rsp, rsp + 8)` (`step_accessesIn`). B5 says that slot is readable. So
no accepted routine can fault on a memory access, whatever its proof relies on. And since the
routine writes no memory at all, every `ret` reads the original `ra`, which is the CET
shadow-stack claim in PLAN.md.

The proofs go by cases on the admitted constructors, through `Instr.interp`
(`Semantics.lean:953-962`) and `Operation.interp` (`Semantics.lean:435-836`). They are not
written yet (Q11). `Operation.interp` is large (it needs `maxHeartbeats 1000000` to elaborate),
so the proof will probably go constructor by constructor, with one lemma per row of §6.2.

**What changes later.** Milestones 5 and 8 replace `InRetSlot` with "in the return slot, the
reservation `[rsp − d, rsp)`, the routine's constants, or a borrowed object's readable
footprint", with the full byte span of every access, including read-modify-write. The tree
predicate and the two lemma shapes stay the same.

---

## 8. The manifest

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
  "theorems": {"frozen": "double._asm_frozen", "subset": "double._asm_subset",
               "layout": "double._asm_layout", "verified": "double._asm_verified"},
  "inputs": [],
  "source": "# asm_extern emitter 1 …\n",
  "sourceSha256": "…"
}
```

- `program` is the literal of §5.2 as a constructor tree: an array of directives (not a nested
  `List.cons`), each node `[constructor, args…]`. Width indices are kept (`Operation.lea` carries
  `Width.W64`). Type arguments that are fixed by the position (`Instr ConstExpr` on `Directive`,
  the element type of `Option`) are omitted, and the decoder supplies them. Leaves are `{"str": s}`, `{"nat": "n"}` (decimal string), `{"int64": "n"}`
  (the `n` of `BitVec.ofNat 64 n`, decimal, `0 ≤ n < 2^64`), `{"u8": "n"}`. Numbers are strings,
  so no JSON reader rounds them. The tree is produced from the literal `Expr` (not from a
  value), so the manifest is the checked literal.
- `constants` must be empty in version 1. Milestone 5 fills it.
- `inputs` lists every `include_asm` file with its path relative to the package and its SHA-256
  at elaboration time (§11).
- `source` is the emitter's output for `program` (§9.1). The facet assembles exactly this text.
  The object check compares the object with `program`, not with `source` (§9.2), so an emitter bug
  is caught.
- Unknown fields are errors. A reader accepts exactly the versions it knows. Any change to the
  meaning of a field bumps `version`.

### 8.2 Where it is stored, and how the facet reads it without a cast

The attribute stores the same text in two places:

1. **A declaration** `foo._asm_manifest : String`, whose value is a string literal. It is added
   with `addDecl` inside `withExporting`, so that its value is in the exported `.olean`. For a
   private `foo`, the name is private and the declaration lives only in the private part.
2. **The environment extension** `AsmExternal.manifestExt`, whose entries are the names of these
   declarations. In-Lean consumers (`#asm_extern_info`, the difftest generator) use it per
   imported module, through the typed API (`getModuleEntries`).

The facet reads only the declarations:

```lean
-- in lakefile.lean; `readModuleDataParts` is a safe `def` in v4.37.0-rc2 (Environment.lean:2163)
let parts ← #[olean, olean.addExtension "server", olean.addExtension "private"].filterM (·.pathExists)
let datas ← readModuleDataParts parts
for (d, _) in datas do
  for c in d.constants do
    if let .str _ "_asm_manifest" := c.name then
      match c.value? (allowOpaque := true) with
      | some (.lit (.strVal s)) => manifests := manifests.insert c.name s   -- then Json.parse, fromJson?
      | _ => error s!"asm_extern: {c.name} is not a manifest string"
```

`ModuleData.constants : Array ConstantInfo` (`Environment.lean:108-135`) is a typed field, so
this code has no `unsafeCast`, and reads no `EnvExtensionEntry`. The only unsafe operation is
inside `readModuleDataParts` (`CompactedRegion.read`), which is the same trust as Lean's own
`import`, and Lean checks the `.olean` header and version. [elaborated: in a `module` file, a
manifest declaration added this way was read back by this code from all three parts. The parts
are chained, so each one lists it, and the facet deduplicates by name, requiring equal text.]

**Region lifetime.** The strings live in the compacted regions. The facet copies each one
(`String.mk s.toList`, which allocates a fresh object), then frees every region in a `finally`
block (`CompactedRegion.free`, one `unsafe` call behind `@[implemented_by]`), and keeps no other
reference. Q3 asks whether a cheaper copy is guaranteed fresh.

**Inventory.** For each module:
- every `X._asm_manifest` decodes, with `decl = X`, `module` = this module, and
  `symbol = X.mangle "asm_extern_"`;
- the set of `X` with `X._asm_manifest` equals the set of `X` with `X._asm_frozen`. The attribute
  always adds both, so a difference means a change in Lean's export levels dropped one;
- symbols are unique.

The facet writes the module's inventory (the sorted symbol list) next to its object. The image
check requires every `asm_extern_*` symbol defined or referenced in a linked image to be in the
union of the linked modules' inventories (§9.3). A missing manifest therefore fails the build
in at least two places, and is never read as "no entries". Q1 asks whether this is enough.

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
	.protected	S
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
- **Visibility `protected`**: `S` is exported from a shared library but always binds locally, so
  it cannot be interposed. `hidden` would break a call from another shared object, which is
  possible when packages are built as separate shared libraries (Q6).
- **Instructions**, one per line, a tab, the mnemonic, a tab, the operands:

| Form | Text |
|---|---|
| sized operations (`mov`, `add`, `adc`, `sub`, `sbb`, `and`, `or`, `xor`, `cmp`, `test`, `inc`, `dec`, `neg`, `not`, `mul`, `imul`, `div`, `idiv`, `shl`…`rcr`, `shld`, `shrd`, `xchg`, `btc`, `bswap`, `lea`) | mnemonic + `b`/`w`/`l`/`q` always, AT&T operand order (`addq $-5, %rax`, `cmpq %rsi, %rdi` for `cmp rdi rsi`) |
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

`lake exe asm_extern_objcheck <manifest.json> <S.o>` is a Lean executable of this package. It
imports Kraken and the program decoder. The facet fetches and runs it after assembling each
routine. It uses `llvm-objdump` (the LLVM MC disassembler, independent of GNU `as`) and
`llvm-readobj --elf-output-style=JSON` (both present in LLVM 15 here). Every condition below must
hold, or the build fails:

1. **File.** ELF64, `EM_X86_64`, `ET_REL`.
2. **Sections.** Exactly `.text.S` (`SHT_PROGBITS`, flags exactly `SHF_ALLOC|SHF_EXECINSTR`,
   alignment 16), `.note.GNU-stack` (size 0, no flags), `.symtab`, `.strtab`, `.shstrtab`, and
   `.text`, `.data`, `.bss` with size 0 (`as` always creates them). Nothing else: in particular
   no `.rela*`, no `.eh_frame`, no `.note.gnu.property`.
3. **Symbols.** Besides the null symbol, exactly one: `S`, `STB_GLOBAL`, `STT_FUNC`,
   `STV_PROTECTED`, in `.text.S`, value 0, size equal to the section size.
4. **Relocations.** None.
5. **Decoding.** Let `D = [(o₁, b₁, i₁), …, (oₘ, bₘ, iₘ)]` be `llvm-objdump -d` of `.text.S`:
   offsets, raw bytes and instruction text. Let `J = [j₁, …, jₙ]` be the `.instr` directives of the
   manifest's `program`, in order. Then:
   - `m = n`, `o₁ = 0`, `oₖ₊₁ = oₖ + |bₖ|`, and `oₘ + |bₘ| =` the section size. No byte is
     outside a decoded instruction, and none is decoded twice;
   - `b₁ ++ … ++ bₘ` equals the section's contents as read by `llvm-readobj --section-data`.
     So the decoder skipped nothing;
   - no `iₖ` is `(bad)` or unknown;
   - label addresses come from the decoding: a label that precedes `jₖ` gets address `oₖ`, and a
     trailing label gets the section size;
   - for every `k`, `parse(iₖ) = resolve(jₖ)`. Here `parse` reads llvm-objdump's AT&T syntax into
     a Kraken `Instr`, with branch targets as absolute offsets (`jne 0x0 <S>` gives offset 0), and
     `resolve` replaces each label in `jₖ` by its address. The comparison is equality of Kraken
     values (`DecidableEq Instr`), not of text.

   `parse` accepts only the forms that the emitter can produce, in LLVM's spelling (for example,
   `leaq (%rdi,%rdi), %rax` for scale 1, `retq` for `ret`, the `# imm = …` comment dropped). It
   rejects everything else. "Compare" therefore means: the same instructions, with the same
   operands, in the same order, at boundaries that cover the section exactly, with every branch
   landing on the instruction that follows its target label.
6. **Constants** (milestone 5): byte-for-byte equality of the data after the last instruction.

Measured on a sample (with `as` 2.41 and `llvm-objdump` 15): `jmp .LS_1` to the next instruction
assembled as `eb 00`, and `jne` back to the entry as `75 f6`, both resolved by `as` with no
relocation. `movq $-1, %rdx` became `48 c7 c2 ff ff ff ff`, and `$81985529216486895` became
`movabsq` (`48 b9 …`).

### 9.3 The linked-image check

`scripts/imagecheck <elf> <inventory dirs…>` wraps `lake exe asm_extern_imagecheck`. It runs on
every test executable and shared library in CI. For each symbol `S` in the union of the
inventories:
- `.symtab` has exactly one definition of `S`: `STT_FUNC`, `STB_GLOBAL`, `STV_PROTECTED`, in an
  executable section, with the manifest's size;
- the `size` bytes at `S`'s address (mapped to the file through the program headers) equal the
  checked object's `.text.S` contents. They are relocation-free in `int-v1`, so equal byte for
  byte;
- no dynamic relocation (`.rela.dyn`, `.rela.plt`) has an offset in `[S, S + size)`;
- `.rela.plt` has no `JUMP_SLOT` for `S`, and `.dynsym` has no undefined `S`, so every caller
  binds directly to this definition;
- every `asm_extern_*` symbol that the image references is in the inventories.

What it cannot see is listed in the manual: whether a caller's *code* passes the right
registers (that is the C compiler, B7), and whether the loader maps the bytes as the file says.

---

## 10. Signature checks

**Supported types and register banks (int-v1).**

| Lean type | C type (`EmitC`) | LCNF impure type | Width in `Holds` |
|---|---|---|---|
| `UInt8` | `uint8_t` | `UInt8` | 8 |
| `UInt16` | `uint16_t` | `UInt16` | 16 |
| `UInt32` | `uint32_t` | `UInt32` | 32 |
| `UInt64` | `uint64_t` | `UInt64` | 64 |
| `Bool` | `uint8_t` | `UInt8` | 8 |
| `USize` | `size_t` | `USize` | 64 (§2.4) |

- Arity at least 1. A nullary extern is declared as a C *variable* (`extern uint64_t S;`), not a
  function (`EmitC.lean:495-498`), so a call would read the routine's first bytes as data.
- At most 6 INTEGER arguments (`rdi, rsi, rdx, rcx, r8, r9`) and 0 SSE arguments in `int-v1`.
  Milestone 5 allows up to 8 SSE arguments, counted independently.
- The result is INTEGER, in `rax`.
- Non-polymorphic. No dependent arrows. The type is matched after `whnfR` (so reducible aliases
  are fine).

**Expected lowered signature.** From the type alone (not from options), the attribute computes the
parameter list `(lean, c, borrow)`, where `borrow` is true exactly when the binder type is marked
`@&`, the result, and the C prototype text
`"<cres> S(<c₁>, …, <cₙ>);"`. All of these go into the manifest (§8.1).

**Where the real lowering is visible, and the checks.** The compiler lowers an `extern`
declaration in `LCNF.toDecl` (`Compiler/LCNF/ToDecl.lean:58-71`): parameters come from the type's
binders, and `borrow := !compiler.ignoreBorrowAnnotation && isMarkedBorrowed type`. The final
signature is available only after compilation, from `getImpureSignature?`
(`LCNF/PhaseExt.lean:167`), and it is what other modules' C emitters use. The attribute runs
*before* compilation (it must set `@[extern]` first). Calling `compileDecls` from inside it to
see the result does not work: the declaration is then compiled twice, and the `.olean` writer
panics (`getImpureDeclIndices … assertion violation`) [elaborated]. So the check has two parts:

1. **At elaboration (attribute).** Run `LCNF.toDecl foo` in `CompilerM`, with the options in scope
   at the declaration. This is the same function, with the same `compiler.ignoreBorrowAnnotation`
   value, that compilation uses moments later. Compare its parameter types and borrow flags with
   the expected ones. A mismatch is an error. This is what catches
   `set_option compiler.ignoreBorrowAnnotation true in @[asm_extern s] def foo (x : @& UInt64) …`:
   the type says borrowed, the compiler will lower it as owned. Q4: this has not been tried yet.
2. **At build time (facet), the final word on types.** Lake builds the module's C file (Lake's
   `Module.cFacet`). For an extern declaration with a `standard all` entry, `EmitC` writes exactly
   one prototype line `"<cres> S(<c₁>, …);"` (`isExternC` is true, so there is no `LEAN_EXPORT`;
   `ExternAttr.lean:124-127`, `EmitC.lean:456-512`). The facet requires that line to occur
   exactly once in the defining module's C, equal to the manifest's `cPrototype`. Elaborated
   output for a three-argument example: `uint32_t asm_extern_foo(uint64_t, uint8_t, uint8_t);`,
   for `UInt64 → Bool → UInt8 → UInt32`.

C prototypes do not show borrow flags. In `int-v1` all parameters are scalars, where a borrow flag
changes nothing at runtime. Part 1 is enough for the `ignoreBorrowAnnotation` fixture, and the
final-signature check of borrow flags lands with objects in milestone 8 (Q5). Callers in other
modules use the defining module's stored signature, so `compiler.ignoreBorrowAnnotation` at a
call site has no effect on the callee's lowering (`ToDecl.lean:58-71` reads the option while
compiling the callee).

---

## 11. Facet hardening and `include_asm`

**Facet order.** For a module `M`:
1. Check the target (x86-64 ELF Linux) **first**, before reading anything, and fail on anything
   else: "asm_extern: target `T` is not supported (x86-64 ELF only)".
2. Read and validate the manifests (§8.2), with the inventory.
3. For each manifest: check `inputs` hashes (below), write `S.s` from `source`, assemble (§9.1),
   run the object check (§9.2), and check the C prototype (§10).
4. `ld -r -o asm_extern.o S₁.o …`. A module with no manifests produces an empty object with only
   `.note.GNU-stack`, after step 1.
5. Write the inventory.

**Trace.** The facet's trace includes the hashes of every `.olean` part it read and of the
module's C file; the target triple; the absolute paths and `--version` output of `as`, `ld`,
`llvm-objdump` and `llvm-readobj`; the exact flags; the emitter version; and the hash of the
`asm_extern_objcheck` executable. Changing any of them rebuilds the object.

**`include_asm`.**
- It no longer calls `stripDirectives`. It parses the file with an explicit directive table:
  - **dropped, outside the routine only** (before the entry label): `.text`, `.globl S`,
    `.type S,@function`, `.p2align`/`.align`/`.balign` (the emitter sets the alignment), `.file`,
    `.ident`, `.section .note.GNU-stack…`;
  - **dropped anywhere**: `.cfi_*` (we emit no unwind tables), and `.size S, …` at the end;
  - **an error anywhere else**: any alignment directive after the entry label, data directives
    (`.byte`, `.long`, `.quad`, … until milestone 5), `.section` other than the above, `.org`,
    `.fill`, `.skip`, `.set`, `.equ`, macros, and every directive not in the table.
- The file's SHA-256 and its path relative to the package go into the manifest's `inputs`.
- **Tracking.** Lean records no file dependencies that Lake could see. The supported setup adds the
  sources to the library's `needs`:

  ```lean
  input_dir asm_sources where path := "MyLib"; filter := .extension "s"
  lean_lib MyLib where
    needs := #[asm_sources]
    nativeFacets := …
  ```

  so editing a `.s` file rebuilds the library's modules. That is coarse, but correct (Q8). As a
  guard, the facet re-hashes each `inputs` file. If it differs: "asm_extern: `MyLib/double.s`
  changed since `MyLib.Double` was elaborated (sha256 a1b2… recorded, now c3d4…). Add the
  directory to the library's `needs` (see the manual)." A stale `.olean` is never linked
  silently. It would also be *sound* to link it, since the object comes from the checked
  literal, but the edit would be ignored.

---

## 12. The attribute, in order

`@[asm_extern spec] def foo …`, at `afterTypeChecking`, `global` only:

1. `spec` exists, has no universe parameters, and its type is a proposition of the form
   `AsmExternal.Implements prog entry f stack` (after `instantiateMVars`, `consumeMData`).
   `ImplementsWith` is rejected. Its original kind is not an axiom (`getOriginalConstKind?`, since
   imported theorems in the module system are exported as axioms; `AddDecl.lean:128-131`).
2. `stack` is a numeral ≤ 128 (it is also proved, as part of `Implements`).
3. Axioms: `collectAxioms spec ⊆ {propext, Classical.choice, Quot.sound}`. Imported declarations'
   axioms come from Lean's precomputed table (`Util/CollectAxioms.lean`). Anything else is an
   **error**, naming the axiom, with a hint for `sorryAx`, `Lean.ofReduceBool`/`Lean.trustCompiler`
   (`native_decide`, `bv_decide`) and auxiliary axioms.
4. `foo` is a non-universe-polymorphic definition. Its type is supported (§10), arity 1–6, with no
   SSE arguments in `int-v1`.
5. `α` is defeq to `foo`'s type. `inst` is defeq to the canonical instance built from the type
   (instance search is not trusted). `f` is defeq to `foo` at `.all` transparency.
6. The freeze (§5): early override check, evaluation, reification, budget, `foo._asm_frozen`.
7. The subset (§6): `IntProfile.admits` in compiled code first, for a located error, then
   `foo._asm_subset` in the kernel.
8. The layout (§4): `foo._asm_layout`. Then `foo._asm_verified`.
9. Signature (§10, part 1).
10. Unreify, emit, write the manifest (§8), and set `@[extern "asm_extern_<foo.mangle>"]`.

Every generated declaration has an internal name (`_asm_…`), and is either a theorem or a
`noncomputable def` (`foo._asm_layout`, `foo._asm_manifest`) that compiled code never references.
In the scratch project, a `def` added by `addDecl` without compilation, and then used from compiled
code, failed the rc2 IR check ("unknown join point") with a panic in `ExplicitBoxing`.

---

## 13. Milestone-1 regression fixtures

Every fixture is a `#guard_msgs` test in `tests/` unless marked *(build)*, which means a Lake
fixture driven by a CI script. The messages are the intended final wording. The milestone-2
error-message pass may polish it, but must keep each fixture's meaning.

| # | PLAN item | Fixture | Expected |
|---|---|---|---|
| 1a | impossible stack reservation | `theorem s : ImplementsWith (2^64) p "f" f` (provable vacuously; the fixture proves it, by unsatisfiability of `Call`), then `@[asm_extern s]` | `asm_extern: `s` must state `AsmExternal.Implements prog entry f (stack := d)`, but its type is …ImplementsWith…` |
| 1b | | `Implements.intro (stack := 200) …` | `decide` failure: `200 ≤ maxStack` is false |
| 1c | | `Implements (stack := n) …` with `def n := 64` | `asm_extern: the stack budget in `s` must be a numeral, but it is `n`` |
| 2a | a program with no layout | duplicate label, spec proved vacuously by `absurd L.unique_labels` | `asm_extern: the program has no well-formed layout: label `a` is defined more than once` |
| 2b | | `jmp memcpy` with no `memcpy:` label | `asm_extern: the program refers to label `memcpy`, which it does not define` |
| 3a | alignment directive inside a routine | `⸨prog| f: … .p2align 4 … ret⸩` (Kraken's `nopalign`) | `asm_extern: alignment directives are not allowed inside a routine (directive 3, `.align 16`): GNU as may emit any number of padding bytes for them` |
| 3b | | `include_asm` file with `.p2align 4` after the entry label | `include_asm: `.p2align 4` at f.s:5: alignment directives are only allowed before the entry label` |
| 3c | | `.p2align 4` before the entry label (clang style) | accepted. The emitted object has no padding (object check) |
| 4a | an override that changes the evaluated program | `@[implemented_by evil] def prog := good` | `asm_extern: the program in `s` depends on `prog`, whose compiled code may differ from its definition (`@[implemented_by evil]`)` |
| 4b | | 4a with `set_option asm_extern.testing.skipOverrideCheck true` | `asm_extern: the kernel rejected `prog = <literal>`: compiled evaluation of the program disagrees with its definition` |
| 4c | | an `@[extern]` helper in `prog`'s computation, early check disabled | as 4b |
| 5 | a computed program | built by structural recursion | accepted. `#check foo._asm_frozen` prints the canonical literal |
| 6a | an opaque program | `opaque p : Program := q` | `asm_extern: could not check that `p` equals its evaluated value: the kernel cannot unfold `p` (it is opaque). Define the program with `def`.` |
| 6b | | `partial def p : Program` | as 6a, "(it is `partial`)" |
| 7 | a nullary extern | `@[asm_extern s] def c : UInt64 := c_prototype` | `asm_extern: `c` takes no arguments. Nullary functions are not supported: Lean's C backend declares a nullary extern as a variable, not a function.` |
| 8a | lowered-signature mismatch, `compiler.ignoreBorrowAnnotation` | `set_option compiler.ignoreBorrowAnnotation true in @[asm_extern s] def foo (x : @& UInt64) …` | `asm_extern: the compiler will pass parameter `x` of `foo` as owned (`compiler.ignoreBorrowAnnotation` is set), but its type marks it borrowed (`@&`)` |
| 8b | lowered-signature mismatch, final C | *(build)* `set_option asm_extern.testing.perturbPrototype true` records a wrong `cPrototype` | facet: `asm_extern: the C prototype of `asm_extern_foo` in Foo.c is `uint32_t asm_extern_foo(uint64_t, uint8_t, uint8_t);`, but the manifest expects `…`` |
| 9a | a `.s`-only edit on an incremental build | *(build)* with `needs`: build, run, edit only `f.s` (and its proof still holds), rebuild, run | the module is re-elaborated, the manifest literal changes, the executable's output changes |
| 9b | | *(build)* without `needs`: the same edit | facet: `asm_extern: `f.s` changed since `M` was elaborated (sha256 … recorded, now …). Add the directory to the library's `needs` (see the manual).` |

The other milestone-1 checks get fixtures too (PLAN.md: "`#guard_msgs` covers every attribute
check"):

| Check | Fixture | Expected |
|---|---|---|
| hard axiom error | spec closed by `native_decide` | `asm_extern: `s` depends on the axiom `Lean.ofReduceBool`. Specs may use only `propext`, `Classical.choice` and `Quot.sound` (no `native_decide` or `bv_decide`).` |
| | spec with `sorry` | `asm_extern: `s` depends on `sorry`` |
| | spec is an axiom | `asm_extern: `s` is an axiom` |
| subset | memory operand (`movq (%rdi), %rax`) | `asm_extern: directive 1 (`movq (%rdi), %rax`) is outside the integer profile: memory operands are not allowed (the only memory access is the final `ret`)` |
| | `push`, `pop`, `call`, indirect `jmp`, `movs`, `stos`, `prefetch` | the same form, with reasons from §6.2 |
| | write to `rsp` (`addq $8, %rsp`) | `…: `rsp` may not be written` |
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
| object check | *(build)* `set_option asm_extern.testing.emitterFault true` (the emitter prints `addq $-4` for `$-5`) | `asm_extern: object check failed for `asm_extern_foo`: instruction 2 decodes as `addq $-4, %rax`, but the program has `addq $-5, %rax`` |
| image check | *(build)* a linked executable whose routine bytes are patched after linking | `imagecheck: bytes of `asm_extern_foo` differ from the checked object at offset 4` |
| facet | *(build)* unsupported target (cross-target configuration) | `asm_extern: target `aarch64-unknown-linux-gnu` is not supported (x86-64 ELF only)` |
| facet | *(build)* private and public declarations, cache hit, transitive import, shared library | build and run, image check passes |
| non-vacuity | every accepted fixture | `Implements.exists_run foo._asm_verified foo._asm_layout` elaborates |

---

## 14. Trusted-base changes

The rows of PLAN.md's table that milestone 1 makes true, and the row it removes:

| Row | After milestone 1 |
|---|---|
| ~~`Kraken.X64.toATT`, and compiled code that runs it~~ | removed: `toATT` is not used |
| Compiled code of Init, Std, Lean and Kraken | only evaluates `prog` once. The kernel checks `prog = literal`, so a wrong value fails the build |
| Our emitter and GNU `as` agree with Kraken's reading | the emitter covers only §6.2. The object check decodes with LLVM and compares Kraken values (§9.2) |
| The assembler, linker and loader place code as laid out | one section per routine, the image check (§9.3) |
| Our own checkers | the attribute, `Freeze.lean`'s `unreifyProgram`, the facet, `asm_extern_objcheck`, `imagecheck`. The subset check is *not* in this row: it is kernel-checked, and its meaning is tied to Kraken by §7's lemmas |
| A real call meets `SysV.Call` | B1–B10 of §3.3 |
| The stack budget `d ≤ 128` lies in the red zone | B4 |
| The supported CPU profile | x86-64-v1, the matrix of §6.2 |

---

## 15. Open questions

- **Q1 (inventory).** Is §8.2's inventory enough: manifests matching frozen theorems, plus
  image-level coverage of every `asm_extern_*` symbol? An alternative is a separate per-module
  index declaration, which the attribute cannot append to incrementally.
- **Q2 (where the manifest lives).** PLAN.md says "in the env extension". This note keeps the
  extension (for Lean-side tools), but has the facet read a typed declaration instead, to avoid
  casting `EnvExtensionEntry`. Is a declaration per routine acceptable? The alternative that keeps
  the extension as the only store is a helper executable that imports the module environment
  (typed, but it loads every transitive `.olean` per module).
- **Q3 (region lifetime).** Is `String.mk s.toList` guaranteed to produce an object outside the
  compacted region? (It allocates a new list and string, so it should be.) Or should the facet
  simply never free, and say so?
- **Q4 (attribute-time `toDecl`).** Running `LCNF.toDecl` from the attribute has not been tried.
  It must not leave state in the environment (it runs in `CompilerM`, whose state is discarded).
  It is also unconfirmed that a scalar `@&` parameter gets `borrow := true` in LCNF. Only object
  parameters were observed (`(obj, true)`, and `(obj, false)` under `ignoreBorrowAnnotation`).
- **Q5 (final borrow flags).** Checking the *final* borrow flags needs the impure signature after
  compilation, which only an importing executable can read without a cast. Deferred to milestone 8
  by this note. Is part 1 of §10 enough for milestone 1?
- **Q6 (visibility).** `protected` rather than `hidden`, so that cross-shared-library calls work.
  Are protected function symbols safe with every linker we care about (copy relocations and
  canonical PLT entries apply to address-taken symbols; Lean only calls these directly, through
  `foo___boxed` wrappers for closures)? Should the facet pick `hidden` when linking statically?
- **Q7 (CET notes).** With `-mx86-used-note=no` and no `GNU_PROPERTY_X86_FEATURE_1_AND` note,
  linking our object clears the output's SHSTK/IBT marking. `int-v1` routines are SHSTK-compatible
  (they return to `ra`), but not IBT (no `endbr64`). Should we emit an SHSTK-only property note?
- **Q8 (tracking granularity).** `needs := #[input_dir]` rebuilds every module of the library
  when any `.s` file changes. Is there a per-module mechanism in Lake 4.37 that we missed?
- **Q9 (`USize`).** §2.4 encodes `USize` through `toUInt64`, relying on the kernel not knowing
  `numBits`. Is that the right statement, or should `USize` wait?
- **Q10 (module system).** If `prog` is imported from another module without `@[expose]`, the
  kernel cannot unfold it and the freeze fails. Require `@[expose]` (with a hint), or require the
  program in the same module?
- **Q11 (access lemmas).** `step_accessesIn` and `step_rsp` (§7) are stated, not proved. If a
  uniform proof over `Operation.interp` turns out too slow, the fallback is one lemma per
  admitted constructor. Either way the lemmas must land before the attribute claims the access
  rule.
- **Q12 (well-founded recursion).** What the kernel does with a program defined by well-founded
  recursion (reduce, time out, or get stuck on `Acc.rec`) should be pinned by a fixture. Every
  outcome is sound.
- **Q13 (`as` acceptance vs. `immFits`).** The immediate ranges are what the encodings allow. If
  GNU `as` accepts less (or warns, which `--fatal-warnings` makes an error), the build fails
  closed. Should the ranges be tightened to what `as` accepts silently, so that the error is the
  attribute's, not the assembler's?
- **Q14 (frame satisfiability).** `call_satisfiable_frame` is stated, not proved. Non-vacuity
  needs only `call_satisfiable`, which is proved.
- **Q15 (Kraken's undefined behaviour elsewhere).** `bsf`/`bsr` are excluded because Kraken
  defines what the SDM leaves undefined. The other admitted rows should be audited the same way
  (flags after shifts by 0, `rcl`/`rcr` OF for counts other than 1, `imul` SF/ZF, `shld`/`shrd`
  with large counts) against `Semantics.lean`. The review is asked to look for more.

---

## 16. What was elaborated and measured

All against Lean `v4.37.0-rc2`, Kraken `75260379d` and the milestone-0 library, in a scratch Lake
project:

| Item | Status |
|---|---|
| `maxStack`, `ImplementsWith`, `Implements`, `Implements.intro`, the two named-argument `example`s (§2.1) | elaborated |
| `entryState`, `call_satisfiable` (§3.1), `Implements.exists_run` (§3.2) | elaborated and proved |
| `call_satisfiable_frame` (§3.1) | statement elaborated (`sorry`) |
| `unitLayout`, `Directive.isData`, `size_unitLayout_le`, `mkLayout`, `Closed`, the `dup` lemma (§4) | elaborated and proved. Layout for 502 directives: 58 ms; direct `decide` on `size`: 16 s |
| freeze prototype (§5): `evalExpr`, reification via Kraken's derived `ToExpr` with the `Int64` numerals rewritten to the canonical form, `addDecl` of `prog = lit` with `Elab.async := false` | elaborated. 7 directives: 1 ms; 502 directives: 25 ms. `#print axioms`: none. Opaque and `implemented_by` fixtures rejected by the kernel; structural recursion accepted |
| `IntProfile` (§6.1) and its three fixtures | elaborated. `admits` on 502 directives by `decide +kernel`: 366–445 ms |
| `AccessesIn`, `InRetSlot`, `Leaves`, `RetAt`, `step_accessesIn`, `step_rsp` (§7) | definitions elaborated, lemma statements with `sorry` |
| manifest as a declaration in a `module`, read back with `readModuleDataParts` from all parts without a cast (§8.2) | done |
| `getImpureSignature?` after compilation; `compileDecls` inside an attribute panics at `.olean` write; C prototype lines (§10) | observed |
| `as --64 -mx86-used-note=no`, `llvm-objdump -d -r`, `llvm-readobj --elf-output-style=JSON` on a sample routine (§9) | observed |

Not elaborated: the hand-written `reifyProgram`/`unreifyProgram` (§5.2), the emitter (§9.1),
the object and image checks (§9.2–9.3), the facet changes (§11) and the attribute (§12).
