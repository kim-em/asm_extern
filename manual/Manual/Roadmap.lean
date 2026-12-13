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
 * *Integer types only*: `UInt8`, `UInt16`, `UInt32`, `UInt64`, `Bool` and `USize`, at most six
   arguments, and one result.
 * *Leaf routines*: register operands only, no calls, no indirect jumps, no stack frame beyond
   the 128-byte red zone.
 * *`USize` proofs must hold at both widths.* The kernel cannot reduce `System.Platform.numBits`,
   so a `USize` spec must also be true for 32-bit `USize`. Bitwise operations, comparisons and
   constants work; wrapping arithmetic such as `x + y` cannot be proved yet.
 * *Only checked images carry the guarantee.* Lake's own link (`lake build`, `lake exe`) is
   object-checked only. Calls across shared libraries, indirect entry under CET's indirect-branch
   tracking, the interpreter (so `#eval` runs the prototype, not the assembly) and the LLVM backend
   are outside the guarantee.
 * *`include_asm` files are tracked per library*, so editing one `.s` file rebuilds every module
   of its library.
 * *Proofs are manual.* Each proof repeats about eight lines of frame bookkeeping before the
   part that is specific to the routine.
 * The table that ties each admitted instruction to the Intel and AMD manuals has not yet been
   audited against them.

# What is coming

 * *Adversarial ABI tests*: differential tests that call every routine and its compiled prototype
   on edge cases, with garbage in the unused register bits and canaries in the callee-saved ones.
 * *`asm_vcgen`*, a tactic that does the frame bookkeeping, so that a straight-line routine is
   proved `by asm_vcgen`, perhaps followed by one closing tactic.
 * *Floats*: `Float32` and `Float` arguments and results in `xmm` registers, with precise rules for
   NaNs, and a bridge to real-number reasoning through Mathlib.
 * *Lean objects*: borrowed `ByteArray`, `FloatArray` and `String` arguments, read-only, with a
   per-step rule that every memory access stays inside the object.
 * *`asm_extern def`*, a single command that takes the declaration, the assembly and the proof
   together.
 * *`#eval` support*, and `USize` specs that may assume a 64-bit platform.
 * *AArch64*, as a stretch goal: Kraken has a model of the AAPCS64 calling convention, so one
   declaration could carry an implementation and proof per architecture.
