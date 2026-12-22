/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual
import Manual.Imports

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Limitations and roadmap" =>
%%%
tag := "roadmap"
file := "roadmap"
%%%

```lean -show
open Kraken.X64 Kraken.X64.Stack AsmExtern
```

The soundness work of the first release is complete; most of the work on usability is still to
come.

# Limitations today

 * *x86-64 Linux only*, ELF images, with the toolchain `v4.38.0-rc2`.
 * *Scalar signatures, and borrowed objects*: the unsigned and signed integer types, {name}`Bool`,
   {name}`Char`, {name}`Float32`, {name}`Float`, enumerations, single-field structures and {name}`Subtype` over these,
   and erased {lean}`Prop` and `(α : Type)` arguments; borrowed `@& ByteArray`, `@& FloatArray`,
   `@& String` and `@& Array T` arguments for `T` one of {name}`UInt8`, {name}`UInt32`, {name}`UInt64` and
   {name}`Float`, read only; an owned `ByteArray` first argument with a `ByteArray` result, updated
   in place when its count is 1 ({ref "in-place"}[In-place routines]); at most six
   integer and eight floating-point arguments in registers (up to 16 more
   on the stack), and one result. Other type arguments, {name}`Unit`, closures, monadic types, other owned
   objects and object results, and other boxed values are rejected.
 * *Leaf routines*: no calls, no indirect jumps, no jump out of the routine except an in-place
   routine's jump to its fallback, a stack frame of at most 4096 bytes.
   Memory operands are the routine's constants, its stack slots at `disp(%rsp)`, loads
   from borrowed objects, and stores into the data of an in-place routine's owned array.
 * *{name}`USize` specs may assume a 64-bit platform, and nothing more.* A spec stated as
   `System.Platform.numBits = 64 → Implements …` can use the premise, so wrapping arithmetic such
   as `x + y` can be proved; a spec without it must also be true for 32-bit {name}`USize`.
 * *Only checked images carry the guarantee.* Lake's own link (`lake build`, `lake exe`) is
   object-checked only. Calls across shared libraries, indirect entry under CET's indirect-branch
   tracking, the interpreter and the LLVM backend are outside the guarantee, and an image that
   links a C library or other objects cannot be image-checked
   ({ref "link-inputs"}[What a checked link may contain]).
 * *`#eval` runs the Lean prototype, not the assembly*, with a warning that says so (`#reduce`
   warns likewise); only compiled executables run the assembly. `#eval` of a term that calls an `@[asm_extern]`
   declaration through another definition of the same module is refused, since the interpreter
   has no code for it; through a definition imported from another module it fails with Lean's
   "could not find native implementation" error.
 * *`include_asm` files are tracked per library*, so editing one `.s` file rebuilds every module
   of its library.
 * *`include_asm` reads literal constants only*: a data directive with a symbolic value, such as
   a jump table, is refused. An alignment directive aligns a constant relative to the start of
   the constants, which is at a multiple of 16 only when an aligned 16-byte load (`movaps`,
   `movapd`, `movdqa` or `pcmpeqb`) reads a constant.
 * *{tactic}`asm_exec` handles leaf routines whose memory accesses are loads*, and an in-place
   routine's stores into its owned array, of the
   routine's own constants (at `L(%rip)` or through a table index) and of its object arguments,
   whose bounds it states as arithmetic goals, and accesses to its stack slots and stack
   arguments. A loop needs a block spec at its head, proved by {name}`Block.loop` from one
   iteration whose precondition and measure you write ({ref "large"}[Proving large routines]).
   Stack accesses that overlap at different offsets or widths need a proof by hand.

# What is coming

 * *Owned Lean objects and object results* beyond the in-place update of an exclusive `ByteArray`,
   which need a contract for the allocator and the reference counts.
 * *AArch64*, as a stretch goal: Kraken has a model of the AAPCS64 calling convention, so one
   declaration could carry an implementation and proof per architecture.
