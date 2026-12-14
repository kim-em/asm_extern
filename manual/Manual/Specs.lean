/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual
import Manual.Imports

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

-- The longest lines are proofs copied from the tests.
set_option verso.code.warnLineLength 100

#doc (Manual) "Writing specs and proofs" =>
%%%
tag := "specs"
file := "specs"
%%%

```lean -show
open Kraken.X64 Kraken.X64.Stack AsmExternal
namespace Manual.Specs
```

A routine has three parts that you write: a prototype, a program and a spec.
This chapter explains what the spec says, walks through a proof, and shows the two ways to
supply the assembly.

# What `Implements` says

The spec of a routine is a theorem of the form

```lean -keep
example (prog : Program) (f : UInt64 → UInt64) : Prop :=
  Implements prog "entry" f
```

where `prog` is a Kraken `Program`, `"entry"` is the label where the routine starts, and `f` is
the Lean function it computes.
Informally, `Implements prog "entry" f` says:

:::paragraph
_Wherever the code is placed in memory, whatever the return address, and whatever the rest of
memory holds, if you call the procedure at `entry` the way the System V calling convention says,
then every execution returns to the caller, and when it does:_

 * _the result register `rax` holds `f` applied to the arguments that were in `rdi`, `rsi`, …;_
 * _the stack pointer is back where the caller expects it, and the direction flag is clear;_
 * _the callee-saved registers `rbx`, `rbp` and `r12`–`r15` are unchanged;_
 * _the caller's memory is unchanged._
:::

A few details make the statement precise:

 * *Every execution.* Kraken's `Eventually` is total correctness: every path terminates, and
   where the machine leaves a value undefined, the proof must work for every choice.
 * *Narrow types.* Arguments narrower than 64 bits only fix the low bits of their register (the
   rest is garbage, as the ABI allows), and a narrow result only needs to be right in the low bits
   of `rax`. A `Bool` is a `uint8_t` that is 0 or 1.
 * *The stack budget.* `Implements` takes an optional stack budget, `Implements (stack := d) prog
   "entry" f`, with a default of 0. It is the number of bytes below the return address that the
   routine may use. It must be at most 128, the size of the System V ABI's _red zone_, which
   signal handlers leave alone. A routine never moves `rsp` (except by its final `ret`), and a
   budget above 128 makes the theorem unprovable, so no choice of budget makes the statement
   vacuous.
 * *Nothing else is touched.* Since the caller's memory is an arbitrary frame that must come back
   unchanged, a routine can only read and write its own return slot and stack budget.
   (Kraken gives back the return slot as eight bytes of unspecified value.)

The library also proves that the statement is not vacuous.
For every budget up to 128 there is a machine state satisfying the call precondition, and the
attribute builds a concrete layout of the program, so a proof of `Implements` describes at least
one real run of the model.

# Walking through `double`

The prototype and the program are:

```lean
def double_prototype (x : UInt64) : UInt64 := x + x

def prog : Program := ⸨prog|
double:
  leaq (%rdi,%rdi), %rax
  ret⸩
```

The `⸨prog| … ⸩` syntax parses AT&T assembly at elaboration time into a `Program` value: a list
of labels and instructions that Kraken gives a semantics to.

The spec and its proof are:

```lean
theorem double_spec : Implements prog "double" double_prototype := by asm_vcgen
```

`asm_vcgen` runs the program symbolically and proves the calling convention. That leaves one
goal, `x.toBitVec + x.toBitVec = (double_prototype x).toBitVec` for every `x`, which `simp`
closes. When `simp` does not close the goal, `asm_vcgen` leaves it as the only goal, and a
closing tactic such as `grind` or `bv_omega` follows ({ref "examples"}[Examples]).

## What `asm_vcgen` does

The same proof, written out:

```lean
example : Implements prog "double" double_prototype := by
  refine Implements.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) [argRegs, double_prototype, ← UInt64.toBitVec_inj]
    intro x hx
    rw [hx]
```

 1. `Implements.intro` fixes the stack budget at 0 and checks by `decide` that it is at most 128
    and that the label `double` exists. The `rw` unfolds the call specification, for an
    arbitrary caller frame `R` and return address `ra`. `rintro` introduces the entry state `t`,
    the clear direction flag `hdf`, and the memory at entry `hmem`: the return slot, the stack
    budget and the caller's frame `R`.
 2. `sym => kstep` is Kraken's symbolic execution. It steps through `leaq` and `ret` and leaves
    the state after the `ret`.
 3. `Eventually.done` splits the postcondition. The direction flag is `hdf`, and the six `rfl`s
    hold because the callee-saved registers were not written. The three bullets show that `ret`
    jumped to `ra`, that `rsp` is its entry value plus 8, and that memory is the caller's frame
    with the return slot given back.
 4. The last bullet is the functional goal: `rax` holds `rdi + rdi`, which is
    `double_prototype x` for every `x` held in `rdi`.

Steps 1 to 3 are the same for every leaf routine that makes no memory access other than its
`ret`, and `asm_vcgen` does them. At a conditional jump it splits the path, names the branch
condition `hb₁`, `hb₂`, …, and does them on each side. For step 4 it introduces the prototype's
arguments under their own names, replaces each argument register by its argument, and states the
goal in `BitVec`. It then tries `simp` with the prototype's definition, `simp_all` and `decide`. It reports an
error for a routine with a loop, a call or a memory access, and for one that changes a
callee-saved register.

The last declaration is the attribute:

```lean -keep
@[asm_extern double_spec] def double := double_prototype
```

`@[asm_extern double_spec]` checks that `double` is defined as its prototype, that the spec is
about that prototype and uses no axioms beyond the standard three (`propext`, `Classical.choice`
and `Quot.sound`), and that the program is in the supported subset. It then evaluates the program
once, has the kernel check that the result is a fixed literal, and stores a certificate about that
literal. The build emits assembly from the literal alone.

# Supported signatures

`@[asm_extern spec] def foo := P` needs `foo` to be defined as its prototype `P` (or its
eta-expansion), with 1 to 6 arguments of type `UInt8`, `UInt16`, `UInt32`, `UInt64`, `Bool` or
`USize` (optionally borrowed, `@&`), and a result of one of these types.
Arguments go in `rdi`, `rsi`, `rdx`, `rcx`, `r8` and `r9`, and the result in `rax`.
We hope to support many more signatures in future, including floating-point values and Lean
objects (see {ref "roadmap"}[the roadmap]).

The program must be in the _integer profile_: register operands only, no writes to `rsp`, no
calls or indirect jumps, x86-64-v1 instructions, unique labels, and a final `ret`.
The attribute checks this with a decision procedure that the kernel evaluates.
The same check can be stated and proved directly:

```lean
theorem double_admits : IntProfile.admits prog "double" = true := by decide +kernel
```

# `include_asm` versus inline assembly
%%%
tag := "include-asm"
%%%

There are two ways to write the program.

*Inline*, with `⸨prog| … ⸩`, as above. The assembly is next to its proof. This suits short
routines written by hand.

*From a file*, with `include_asm "f.s"`, which reads a file relative to the Lean file:

```
def prog : Program := include_asm "Max.S"
```

This suits assembly that a compiler printed, because `include_asm` accepts the directives that C
compilers put around a single function. Before the entry label (the first label) it allows
`.text`, `.file`, `.ident`, alignment directives, `.globl` and `.type` for the entry, and the
`.note.GNU-stack` section; inside the routine, `.cfi_*` directives; after `.size` for the entry,
only `.cfi_endproc`, `.ident` and the stack note.
Any other directive, a `;` statement separator, or a directive on a label's line is an error that
names the line.

The file's path and SHA-256 are kept in the program term itself, and recorded with the
certificate.
Lean does not tell Lake which files a module read, so add the directory of assembly files to the
library's `needs`, as in the {ref "quickstart"}[Quick start]. Then editing a `.s` file
re-elaborates the library and checks the proof again.
Without it, the build detects the stale file and stops, without linking the old code, with an
error that says how to fix the lakefile.

```lean -show
end Manual.Specs
```
