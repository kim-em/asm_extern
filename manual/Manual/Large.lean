/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual
import Manual.Imports

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 100

#doc (Manual) "Proving large routines" =>
%%%
tag := "large"
file := "large"
%%%

```lean -show
open Kraken.X64 AsmExtern
namespace Manual.Large
```

{tactic}`asm_exec` proves a routine by running every path through it. That works for a few dozen
instructions. A large routine with many branches has too many paths, and each path's goal is too
big, to prove at once. This chapter shows how to prove such a routine from its parts: each region
of the program gets a spec of its own (a block spec), the blocks are proved one at a time, and
{tactic}`asm_exec` composes them. The worked example is
[`examples/Utf8Hash`](https://github.com/kim-em/asm_extern/tree/main/examples/Utf8Hash), a UTF-8
decoder and hash of 225 instructions with 21 conditional jumps, proved with the default
`maxHeartbeats`.

# Block specs

A block spec `Block p start exits P Q` says: from a state `s` with `P s` at `start`, every
execution of the program `p` reaches one of the `exits`, at exit `e` in a state `s'` with
`Q e s s'`. The start is a label or a directive index (`.idx k`); an exit is a label, an index,
or a `ret` that the block does not run (`.ret`). Two predicates help to state `Q`:
{name}`Writes` `s s' regs` says that `s'` is `s` with the registers `regs`, and {name}`Keeps`
`s s'` says that `s'` has the same stack pointer, callee-saved registers, direction flag and
memory as `s`.

{tactic}`asm_exec` proves a goal `Block p start exits P Q` as it proves an {name}`Implements` goal:
it runs each path from `start` until it reaches an exit, and splits the postcondition there into
one goal per register or fact. Here is a two-block program, its blocks, and the routine from
them:

```lean
def maxadd.prog : Program := ⸨prog|
maxadd:
  movq %rdi, %rax
  cmpq %rsi, %rdi
  cmovbq %rsi, %rax
.Ladd:
  addq %rdx, %rax
  ret⸩

theorem max_blk [Kraken.WellFormedLayout maxadd.prog] :
    Block maxadd.prog "maxadd" [".Ladd"] (fun _ => True)
      (fun _ s s' => Writes s s'
        { s.regs with rax := if s.regs.rdi < s.regs.rsi then s.regs.rsi else s.regs.rdi }) := by
  asm_exec

theorem add_blk [Kraken.WellFormedLayout maxadd.prog] :
    Block maxadd.prog ".Ladd" [.ret] (fun _ => True)
      (fun _ s s' => Writes s s' { s.regs with rax := s.regs.rax + s.regs.rdx }) := by
  asm_exec

def maxadd.prototype (a b c : UInt64) : UInt64 := (if a < b then b else a) + c

theorem maxadd.spec : Implements maxadd.prog "maxadd" maxadd.prototype := by
  asm_exec using max_blk, add_blk
```

`asm_exec using h₁, h₂, …` takes block specs. Where a path reaches the start of one, it applies
the spec instead of running the region, and continues from each of the spec's exits, in the state
that the postcondition describes. With {name}`Writes` that is the state itself. Otherwise the state's
fields become variables (`rax₃`, …), the equations of the postcondition are substituted for them,
and its other facts are hypotheses `h_blk₁`, `h_blk₂`, …. The spec's precondition is a goal; the
conjuncts that {tactic}`asm_exec` does not close are left first, tagged `pre`. A spec does not apply at
the start of the block being proved, so a block that starts where a spec starts runs that region.

Two paths that meet are joined, but not at the start of a spec: there each path keeps its own
branch conditions, which the goals after the spec often need.

# Loops

A loop is a block spec at its head, proved by {name}`Block.loop` from one iteration. The iteration is
a block from the head back to the head or out to an exit, with the precondition `P` at the head, a
measure `μ s` in {name}`Nat` and a value `V s`: back at the head, `P` holds again, `μ` is smaller
and `V` is unchanged; at an exit, the postcondition `Q e s' (V s)` holds. The loop's postcondition is
then `Q e s' (V s₀)` for the state `s₀` at the first visit. The iteration's `Keeps` carries the
memory, so `P` need not state that it is unchanged. `tests/AsmExternTests/Blocks.lean` has a small
one (`sum_body`, `sum_loop`), and {ref "specs"}[Writing specs and proofs] one over a
{name}`ByteArray`. With the loop as a spec, `asm_exec using` proves the routine around it.

# Model functions, one per block

The prototype of a large routine should be written as a composition of small functions, one per
block, in the order the program runs them. Each block's postcondition then states its function of
its inputs, and the proof of a larger block unfolds each function once. A prototype written in
another shape (a different decomposition, or one large definition) makes each composition goal a
proof that two programs agree.

In `examples/Utf8Hash` the functions are in `Utf8Hash/Blocks.lean`. `Utf8.two`, `Utf8.three` and
`Utf8.four` decode a character of two, three or four bytes, as the blocks `.Lmulti`, `.Lthree` and
`.Lfour` do; `Utf8.decode` chooses between them by the first byte, as `.Lone` does; `Utf8.hash8`
hashes eight bytes, as `.Lhash` and `.Lhash8` do; `Utf8.loop` is the loop, with the
sixteen-byte test of `.Lloop` as `Utf8.fast`. The prototype is
`Utf8.loop b.data.toList 0x100000001b3 0 0xcbf29ce484222325`.

The proof has three layers:

 1. `Utf8Hash/Blocks.lean`: a spec for each block, proved by {tactic}`asm_exec` and a closing tactic
    that unfolds that block's function (`utf8_close`).
 2. `Utf8Hash/Loop.lean`: one character (`dec_blk`, `asm_exec using` the decoding blocks), one
    iteration (`iter_blk`, `asm_exec using` the test, hash, character and `.Lmix` blocks), with
    lemmas that unfold `Utf8.loop` once per path (`loop_fast`, `loop_mix`, `loop_bad`,
    `loop_done`), and the loop (`loop_blk`, by {name}`Block.loop`, with the number of bytes left
    as the measure).
 3. `Utf8Hash/Spec.lean`: the routine, `asm_exec using loop_blk b.data.toList h_b.data_sep.choose`,
    where `b` is the argument, `h_b` its fact, and `h_b.data_sep.choose` the frame of its bytes
    ({name}`ByteArray.At.data_sep`; see {ref "specs"}[Writing specs and proofs] for objects).

The whole example builds in about 100 s with a peak of 2.2 GB.

# Build time

Lean limits each declaration to `maxHeartbeats` (200000 by default), a measure of the work done
in elaborating it. A block that is too big shows it in one of two ways: {tactic}`asm_exec` stops
with "symbolic execution ran out of resources", or the declaration fails with "(deterministic)
timeout … maximum number of heartbeats (200000) has been reached", often in the closing tactic
after {tactic}`asm_exec`. With Mathlib, `count_heartbeats in` before the declaration reports what it
uses. Without it, raise `maxHeartbeats` in a scratch file and lower it until the declaration
fails. Do not keep a raised limit in the proof.

The fix is to split the block at a directive index: the first part ends at `.idx k`, the second
starts there. Choose `k` where the value the second part needs is in a register, and state that
value in the first part's postcondition. Give the second part a model function of its own, and
end the first part's function with it. In the example, the blocks for three and four bytes were
first proved over their whole region and went over the limit; they are split at index 180 (after
the code point of a three-byte character is computed) and index 214 (before the fourth byte is
read), with the functions `Utf8.three2` and `Utf8.four3`.

Most of the cost is in the postcondition, not in running the paths. On the whole three-byte
region, {tactic}`asm_exec` takes about 43000 heartbeats with the postcondition {name}`Keeps` alone and about
156000 with the real one. The difference is spent on the goals of the postcondition, one per fact
at each exit of each path: normalizing them, and trying {tactic}`asm_close`, {tactic}`simp` and {tactic}`simp_all` on
each, with a small budget per attempt. The attempts that fail (on the facts about the model
functions, which the block's closing tactic proves) cost about a third of the total, and every
attempt costs more on the later paths, which carry more branch conditions. The closing tactic took
33000 more. No single instruction kind (such as `cmov` joins or the reads of the object's bytes)
dominates. Splitting halves the paths and the facts of each part.

# Kernel costs

Some proofs that elaborate quickly take very long in the kernel. Two causes are worth knowing.

 * *Definitional lemmas over large literals.* {tactic}`simp` uses a lemma proved by `rfl` (marked
   `@[defeq]`; `#print BitVec.toNat_add` shows it, and {name}`Lean.Meta.isRflTheorem` tests it) without
   a rewrite step, so the kernel checks the step by unfolding definitions. Over a sum or product
   with a 64-bit literal, that unfolding can take minutes. In a closing tactic, prefer lemmas that
   are not `@[defeq]`, such as {name}`UInt64.toNat_add`, or rewrite with {tactic}`rw`.
 * *The order of a literal in a sum.* The kernel reduces `Nat.add n c`, with `c` a literal and `n`
   not one, by unfolding `Nat.add` on `c` in unary, and `kstep`'s definitional steps can reach such
   a sum through a named value `x + c`. {tactic}`asm_exec` writes such values, with a literal of at
   least `2^16`, as `c + x`, which
   gets stuck on `x` at once.

A program with constants after its code should give the tail its type,
`code ++ ([.label "LC", …] : Program)`; without it, elaborating `++` unfolds the parsed program
and raises the memory of the file that defines it.

```lean -show
end Manual.Large
```
