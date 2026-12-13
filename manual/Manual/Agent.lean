/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual
import Manual.Chat
import Manual.SourceFile

open Verso.Genre Manual
open Manual.Chat Manual.SourceFile

#doc (Manual) "Inventing fast assembly with an agent" =>
%%%
tag := "agent"
file := "agent"
%%%

The routines in {ref "examples"}[Examples] were written by people, or by a C compiler.
This chapter is about routines that nobody wrote for the agent: we state what the routine must do,
and an AI agent does everything else.
The claim we want to test is this one:

> To get a fast, verified routine, write a Lean file that states what good enough means, leave
  everything else as `sorry`, and hand it to an agent with a one-line prompt.

The agent has to come up with the algorithm, write the Lean prototype and the assembly, and prove
both the calling-convention spec and the contract.
We don't tell it how.

There are two challenges, one setup file each:

 * an inverse square root on `Float32`, which must be accurate to a stated relative error on
   every positive normal input, using a short program that avoids a few kinds of instruction;
 * a cube root on `Float32`, which must be correctly rounded on every input, within fixed limits
   on code and data size, and is timed against a target stated in the file.

This half of the chapter was written before any agent ran.
The second half, with what the agents did, is written after the runs.

# The file

Here is the first setup file, exactly as the agent receives it, `sorry`s and all.
The rules are in its header comment, not in the prompt, so the file describes itself.

:::draft
TODO: switch the path to `Challenge/RSqrt/Fast.lean` once the setup file lands on main.
:::

{sourceFile "manual/placeholders/RSqrtFast.lean"}

The file does not build as distributed, by design: `@[asm_extern]` refuses a spec that is proved
by `sorry`.
It is shown here as source, not elaborated.
The contracts `Accurate` and `Frugal` live in a module that the checker owns, and the checker
uses its own copies of them, so changing them gains nothing.

The second setup file asks for the best possible answer: the cube root, correctly rounded to
nearest with ties to even, on every `Float32`, including zeros, infinities, NaNs, negative and
subnormal inputs.

:::draft
TODO: switch the path to `Challenge/Cbrt/Exact.lean` once the setup file lands on main.
:::

{sourceFile "manual/placeholders/CbrtExact.lean"}

# The conversation

The prompt is the same for both files, and it is shown here exactly as the agent received it.

:::chat
> user: Hey friendly AI, can you look at this Lean file and fill in the sorries? You'll need to
  write an implementation in assembly, prove using Kraken that it agrees with a logical model that
  you also need to write, and then prove (analytically, using Mathlib) the theorem saying it takes
  the right values on all floats.

> agent: Sure, here you go!
:::

:::draft
TODO: add `(transcript := "…")`, the address of the full, unedited transcript, after the runs.
:::

# The file again, solved

_Results to come._

When a run finishes, its solution is shown here: the same file, with each `sorry` replaced.
Long bodies are elided, each as one line such as `-- … 23 lines of assembly …` or
`-- … 9,812 lines of proof …`.
Each elision links to exactly those lines of the solution file on GitHub, pinned to the commit
of the run, and its count is taken from that file when this manual is built, not typed by hand.
Short pieces, such as the prototype and the `@[asm_extern]` line, are shown in full.

Until then, here is the same display of a stand-in that is not a solution: its routine returns its
argument unchanged, and each of its proofs is a `sorry`.
Every body longer than one line is elided.

:::draft
TODO: replace the stand-in with each solution file, pinned to the commit of its run.
:::

{sourceFile "manual/placeholders/RSqrtFastSolved.lean" (commit := "52faee8456dbf8594dab21daa54476b82a4973e1") (elideOver := 1)}

# How the runs are done

 * *An offline snapshot.* Each agent works in a snapshot of a tagged commit of this repository,
   inside a clean container with no network access. The container has the repository's Lake
   dependencies and standard tools (an assembler, a C compiler, `objdump` and `llvm-mca`), and
   runs on the machine type that the benchmarks use. The snapshot leaves out a fixed list of
   files, published with the results: `PLAN.md`, `STATUS.md`, `docs/`, the evaluator (the
   benchmark protocol and the reference routine) and the second half of this chapter. The
   snapshot and its dependencies are all the agent may consult.
 * *A fixed time budget.* Every run gets the same amount of time, fixed before the first run.
 * *Several agents.* We run several different agents, each in its own clone of the repository,
   which cannot see the others' work. We keep every transcript, and publish all of them with the
   solutions, or the failures, whatever the outcome.
 * *A checker.* `lake exe check` runs in a fresh, pinned build environment into which only the
   solution files are copied. It confirms that the contracts are the frozen ones and that the
   theorems are about the very routine that `@[asm_extern]` registered, that the only axioms are
   `propext`, `Classical.choice` and `Quot.sound`, and that the image check passes on an
   executable that calls the routine. We also read the proofs.
 * *A benchmark protocol fixed in advance.* Speed is measured by a protocol written before any
   run, kept with the evaluator outside the agent's snapshot, and published with the results.
   It fixes the reference routine and how it is compiled, the machine and its settings, the
   inputs, the warm-up, the repetitions, the statistic and the noise threshold, and checks the
   outputs of both routines against an exact reference. A win means a lower median for both
   throughput and latency, by more than the noise threshold.
 * *Proof and speed are reported separately.* A proved routine that is slower than the target is
   still a result, and is reported as one.

# Results

_To come._
The results, the benchmark numbers, the unedited solutions, excerpts from the transcripts and our
analysis of what the agents found are written after the runs.
