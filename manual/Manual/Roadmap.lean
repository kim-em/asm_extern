/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual

open Verso.Genre Manual

#doc (Manual) "Limitations and roadmap" =>
%%%
tag := "roadmap"
file := "roadmap"
%%%

`asm_external` is pre-release. The soundness work of its first milestone is complete; most of the
work on usability is still to come. The current status is in
[`STATUS.md`](https://github.com/kim-em/asm_external/blob/main/STATUS.md), and the plan, with
acceptance criteria for each milestone, in
[`PLAN.md`](https://github.com/kim-em/asm_external/blob/main/PLAN.md).

# Limitations today

 * *x86-64 Linux only*, ELF images, with the toolchain `v4.37.0-rc2`.
 * *Scalar signatures, and borrowed objects*: the unsigned and signed integer types, `Bool`,
   `Char`, `Float32`, `Float`, enumerations, single-field structures and `Subtype` over these,
   and erased `Prop` arguments; in the float profile, borrowed `@& ByteArray`, `@& FloatArray`,
   `@& String` and `@& Array T` arguments for `T` one of `UInt8`, `UInt32`, `UInt64` and
   `Float`, read only; at most six
   integer and eight floating-point arguments in registers (the float profile takes up to 16 more
   on the stack), and one result. Type arguments, `Unit`, closures, monadic types, owned
   objects, object results and other boxed values are rejected.
 * *Leaf routines*: no calls, no indirect jumps, no stack frame beyond the 128-byte red zone.
   Memory operands are the float profile's constants, its stack slots at `disp(%rsp)`, and loads
   from borrowed objects.
 * *`USize` proofs must hold at both widths.* The kernel cannot reduce `System.Platform.numBits`,
   so a `USize` spec must also be true for 32-bit `USize`. Bitwise operations, comparisons and
   constants work; wrapping arithmetic such as `x + y` cannot be proved yet.
 * *Only checked images carry the guarantee.* Lake's own link (`lake build`, `lake exe`) is
   object-checked only. Calls across shared libraries, indirect entry under CET's indirect-branch
   tracking, the interpreter (so `#eval` runs the prototype, not the assembly) and the LLVM backend
   are outside the guarantee.
 * *`include_asm` files are tracked per library*, so editing one `.s` file rebuilds every module
   of its library.
 * *`asm_vcgen` handles leaf routines without memory access*, other than loads of a float-profile
   routine's own constants (at `L(%rip)` or through a table index), whose bounds it states as
   arithmetic goals, and of its stack slots and stack arguments. A routine with a loop, or with
   stack accesses that overlap at different offsets or widths, needs a proof by hand.

# What is coming

 * *Adversarial ABI tests*: differential tests that call every routine and its compiled prototype
   on edge cases, with garbage in the unused register bits and canaries in the callee-saved ones.
 * *`asm_vcgen` for loops*, over Kraken's `tailrec_loop` with a user-supplied invariant.
 * *Floats*: `Float32` and `Float` arguments and results in `xmm` registers, with precise rules for
   NaNs, and a bridge to real-number reasoning through Mathlib.
 * *Owned Lean objects and object results*, which need a contract for the allocator and the
   reference counts.
 * *`asm_extern def`*, a single command that takes the declaration, the assembly and the proof
   together.
 * *`#eval` support*, and `USize` specs that may assume a 64-bit platform.
 * *AArch64*, as a stretch goal: Kraken has a model of the AAPCS64 calling convention, so one
   declaration could carry an implementation and proof per architecture.
