# Milestone 8a design note: stack memory

Milestone 8a lets a `float-v1` routine use the stack: loads and stores in its reservation, which
is part of the red zone, and loads of the arguments that the psABI passes on the stack. With it,
the `stack` budget of `ImplementsFloat` becomes usable, and a routine may take more than six
INTEGER or more than eight SSE arguments. This note fixes the statement, the admitted operand
forms, the access rule, what is trusted, and what is checked where. Section numbers of the form
S§n refer to `docs/soundness.md`, F§n to `docs/floats.md`.

The integer profile `int-v1` is unchanged: it still has no memory operand at all (S§7), and a
signature with more than six INTEGER arguments is refused there with a message that points to
`ImplementsFloat (stackArgs := k)`. Every `int-v1` routine is also a `float-v1` routine, so a
routine that needs stack memory states its specification with `ImplementsFloat`.

## 1. The statement

```lean
def ImplementsFloat (prog : Program) (entry : Kraken.Label) (f : α)
    (stack : Nat := 0) (stackArgs : Nat := 0) : Prop :=
  stack ≤ maxStack ∧ stackArgs ≤ maxStackArgs ∧ ImplementsFloatWith stack stackArgs prog entry f
```

`maxStack` is 128 (the red zone) and `maxStackArgs` is 16. `ImplementsFloatWith d k` quantifies
over the frame `R`, the return address `ra` and a list `sa` of exactly `k` words, the stack
arguments. The memory at entry is

```
RetCell ra rsp ⋆ Reserve d rsp ⋆ Consts prog ⋆ StackArgs sa rsp ⋆ R
```

where `Reserve d rsp` owns `[rsp − d, rsp)` with arbitrary contents, and `StackArgs sa rsp` is the
bytes of the words of `sa`, little-endian, at `[rsp + 8, rsp + 8 + 8k)`. The postcondition
(`SysV.Ret`) requires the same frame `Consts prog ⋆ StackArgs sa rsp ⋆ R` on return, with the
reservation owned again with arbitrary contents. So a proof shows that the constants, the stack
arguments, the return slot and the caller's memory are unchanged, and the reservation is scratch.

The arguments are read from `entryArgs t sa`. In the instances of `SysVFnF`, an INTEGER argument
takes the next free general-purpose argument register, and when none is left, the next word of
`sa`; an SSE argument takes the next free `xmm` register, and when none is left, the next word of
`sa`, whose low 32 or 64 bits are its value (`HoldsInW`). This is the psABI's assignment for
scalar arguments: the arguments that do not fit in registers are pushed in argument order, each in
its own eightbyte, the first at `rsp + 8` on entry. For an INTEGER argument narrower than 64 bits,
nothing is assumed about the upper bits of its word, as for a register (B7).

For a signature with `n` INTEGER and `m` SSE arguments, the number of stack words is
`(n − 6) + (m − 8)` (truncated subtraction), `Signature.stackWords`. The attribute requires the
specification's `stackArgs` to be that number, as a numeral, so the statement cannot quantify
over fewer words than the C caller passes, nor over more.

`ImplementsFloat.intro` (no stack arguments) is unchanged in use. `ImplementsFloat.introArgs` is
its form for `k > 0`.

## 2. The admitted forms

An operand `disp(%rsp)` is a stack operand: base `rsp`, no index, an integer displacement that
fits in a signed 32-bit field. With `n` the width of the access in bytes:

| Form | Admitted when | Use |
|---|---|---|
| `mov{b,w,l,q} disp(%rsp), %reg` | `[disp, disp + n) ⊆ [−d, 0)` or `⊆ [8, 8 + 8k)` | reload, or load a stack argument |
| `mov{b,w,l,q} %reg, disp(%rsp)` | `[disp, disp + n) ⊆ [−d, 0)` | spill |
| `movss`/`movsd disp(%rsp), %xmm` | as for a load | reload, or load an SSE stack argument |
| `movss`/`movsd %xmm, disp(%rsp)` | as for a store | spill |
| an SSE row with a memory source (`addss`, `cvtsi2sdq`, …) at `disp(%rsp)` | as for a load | operate on a stack value |

Everything else that touches `rsp` stays out: `push`, `pop`, `call`, `sub`/`add`/`lea` into `rsp`,
an index register with base `rsp`, a store from an immediate, and integer ALU instructions with a
memory operand (as before). `rsp` is written only by `ret`. A store is never admitted at `0(%rsp)`
(the return address), above it (the stack arguments and the caller's frame), or below `rsp − d`.
These conditions are part of `FloatProfile.admits p entry d k`, which the kernel evaluates on the
literal, so a routine whose accesses go anywhere else has no certificate. The emitter gives the
reason (`the 8-byte stack store at 0(%rsp) lies outside the reservation [rsp - 8, rsp) …`).

An access need not be aligned to its width. That an unaligned access does not fault is B15
(alignment checking is off), as for constant loads.

## 3. The access rule and the first return

The first-return theorem of F§8 generalises to stack memory. `CertifiedFloat.firstReturn` now
states, for an admitted program, that every step before the first `ret`

- reads only spans in `readSpan`: the constants (or, for an indexed load, the entry memory, as
  before), the reservation `[rsp − d, rsp)`, or the stack arguments `[rsp + 8, rsp + 8 + 8k)`;
- writes only spans inside the reservation (`InRes`);
- keeps `rsp`, and keeps data memory outside the reservation (`Keep`: every description of the
  memory as the reservation and a frame `X` still holds after the step).

`FirstReturnF` carries the read and write predicates and the memory invariant as parameters; the
`int-v1` theorem is the case with no reads, no writes and memory unchanged. The step lemmas are
`StepOKW` (a store: one write request, of the full span of the access, inside the reservation, and
memory changed only there) and the stack cases of `StepOKA` (a load inside the reservation or the
stack arguments); `instr_safeR` dispatches every admitted instruction to one of them. The
reservation and the stack arguments are present in memory at every step (`HasStack`), since the
entry memory has them and `Keep` preserves them.

Because every stack access is at a fixed offset from the entry `rsp`, and `rsp` does not change
before the `ret`, the accessed spans do not depend on the contents of memory. So the question that
the locality lemma answers for indexed loads (S§15, F§6.3, proved in milestone 8 as
`CertifiedFloat.firstReturn_frame`) does not arise for stack accesses:
their spans are inside the reservation or the stack arguments for every frame `R`, not only the
empty one. No locality lemma is needed for this milestone.

## 4. Non-vacuity

`floatCall_satisfiable` and `ImplementsFloat.exists_run` now take `k` words. The witness entry
state puts `rsp` at `2^32 − 8 − 8k − pad`, where `pad` is 8 when `k` is odd so that
`(rsp + 8) % 16 = 0`, and its memory is the reservation (zeros), the return address and the stack
words as one contiguous block, together with the constants at `2^32` (disjoint from it). So a
proof of `ImplementsFloat (stack := d) (stackArgs := k)` yields an actual run of the model from a
state with `k` stack arguments.

## 5. What is trusted

The stack adds two facts to the trusted row "A real call meets `SysV.Call`" (S§3.3).

**The red zone is the routine's.** B4a and B4b already say that the 128 bytes below `rsp` are
mapped, writable, and not modified by signal handlers or other code of the same thread, and that
no other thread touches them. Until this milestone no routine wrote there, so the facts were not
yet load-bearing; now a spilled value must survive until it is reloaded, so they are. The sources
are the psABI's red zone (§3.2.2: signal handlers and interrupt handlers do not modify the 128
bytes below `rsp`; the Linux kernel skips them when it builds a signal frame on the same stack),
and Lean's runtime, which runs its stack-overflow handler on an alternate signal stack and does
not otherwise write below a thread's `rsp`. Tools that write into a stopped thread's stack (a
debugger that calls a function in the inferior) are outside the guarantee.

**The stack arguments are where the psABI puts them.** New fact B16: on entry, for a signature
with `k = stackWords` stack words, the eightbytes `[rsp + 8, rsp + 8 + 8k)` hold the arguments that
do not fit in registers, in argument order, each in the low bits of its eightbyte (in the Lean C
representation of B7); they are mapped and readable, and no other agent changes them during the
call. The source is the psABI's parameter passing (§3.2.3) as implemented by the C compiler of
B12, for the scalar C types of the supported signatures. `tests/signatures/` checks it from C for
a signature with integer, `double` and `uint8_t` arguments on the stack, and the Lean test
executable checks it from compiled Lean code.

What is not trusted: the routine's own accesses. That they stay in the reservation and the stack
arguments is proved (§3), and that the object's instructions are the literal's is checked (§6).

## 6. What is checked where

| Stage | Check |
|---|---|
| The attribute | the specification states `ImplementsFloat … (stack := d) (stackArgs := k)` with numerals; `d ≤ maxStack`, `k ≤ maxStackArgs`, and `k = stackWords` of the signature; `int-v1` refuses more than six INTEGER arguments |
| The certificate | `CertifiedFloat lit entry f d k`, whose subset conjunct is `FloatProfile.admits lit entry d k`, evaluated by the kernel |
| The manifest and the reader | the certificate type is rebuilt from the signature with `k = stackWords` (`Manifest.certifiedTypeOf`), so a certificate for any other `k` does not match; the reader records `stack` and `stackArgs` in the object check's request |
| The emitter | prints stack operands as `disp(%rsp)`; it re-checks each access against the same functions (`stackRead`, `stackWrite`) and refuses anything else with the reason |
| The object check | decodes `mov` loads and stores of every width and `movss`/`movsd` stores, compares them with the literal (an edited displacement or a reversed direction fails), and runs the subset check with the request's `stack` and `stackArgs` |
| Image check and replay | unchanged; they apply to the new certificates as to any other |

## 7. `asm_vcgen`

`asm_vcgen` proves `ImplementsFloat (stack := d) (stackArgs := k)` goals for routines with stack
accesses. It names the stack words `stk₁ … stkₖ`, keeps the reservation as a list of pieces, and
at each access frames the slot it touches: the first access to `[o, o + n)` splits the piece
containing it into owned pieces and opens the slot, later accesses at the same offset and width
reuse it, and a load after a store reads the stored value back. On return, the pieces are joined
into the reservation again. What it does not handle, with the error it gives: an access that
overlaps two slots or reuses part of one (at a different offset or width), and a load of part of a
stack argument word (load the whole word and narrow it in a register). Such routines can still be
proved by hand.

## 8. Fixtures

- `tests/AsmExternalTests/StackMem.lean`: `mix` (three spills and reloads at widths 8 and 4 under
  register pressure), `wsum` (a weighted sum of eight `UInt64`, two on the stack) and `xspill`
  (spills through `movsd`/`movss`, reloaded into integer registers), each proved by `asm_vcgen`
  (with two lines of arithmetic for `mix` and `xspill`), registered with `@[asm_extern]`, called by
  the test executable, and replayed; the rejections of a store to the return address, below the
  reservation, to a stack argument, and of a write to `rsp`, by `asm_vcgen` and by the emitter;
  and a specification whose `stackArgs` disagrees with the signature, refused by the attribute.
- `tests/AsmExternalTests/Signatures.lean`: `stackMix`, with six integer and nine `Float`
  arguments and two more integer arguments, three of them on the stack, called from C by
  `tests/signatures/run.sh`.
- `tests/AsmExternalTests/ObjCheck.lean`: emitted and object-checked stack forms at every width,
  both displacement sizes, edited and reversed operands, the emitter's rejections, and agreement
  of the emitter's checks with `FloatProfile.instr` for several budgets.

Kraken needed no change: its `mov`, `movss`/`movsd` and memory-source SSE rows already model
`rsp`-relative operands, through `MachineData.load` and `MachineData.store`.
