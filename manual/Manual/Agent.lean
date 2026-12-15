/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual
import Manual.Imports
import Manual.Chat
import Manual.SourceFile

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Manual.Chat Manual.SourceFile

#doc (Manual) "Inventing fast assembly with an agent" =>
%%%
tag := "agent"
file := "agent"
%%%

```lean -show
open Kraken.X64 Kraken.X64.Stack AsmExtern
```

The routines in {ref "examples"}[Examples] were written by people or by a C compiler.
In this chapter we state what a routine must do, and an AI agent writes it.
The chapter tests the following claim.

> To get a fast, verified routine, write a Lean file that states what good enough means, leave
  everything else as {tactic}`sorry`, and hand it to an agent with a one-line prompt.

The agent chooses the algorithm, writes the Lean prototype and the assembly, and proves both the
calling-convention spec and the contract.
We give it no guidance on how to do this.

There are two challenges, each with its own setup file.

 * an inverse square root on {name}`Float32`, which must be accurate to a stated relative error on
   every positive normal input, using a short program that avoids a few kinds of instruction;
 * a cube root on {name}`Float32`, which must be correctly rounded on every input, within fixed limits
   on code and data size, and is timed against a target stated in the file.

This half of the chapter was written before any agent ran.
The second half, with what the agents did, is written after the runs.

# The file

The first setup file is shown below exactly as the agent receives it, including its {tactic}`sorry`s.
The rules are stated in the file's header comment, and the prompt does not repeat them.

{highlightedFile "Challenge/RSqrt/Fast.lean" "manual/highlighted/Challenge.RSqrt.Fast.json"}

The file does not build as distributed, because `@[asm_extern]` refuses a spec that is proved by
{tactic}`sorry`; the error, and the warnings for the other {tactic}`sorry`s, are marked where
Lean reports them.
The contracts `Accurate` and `Frugal` are defined in modules that the checker owns.
The checker uses its own copies of them, so a solution that edits them is still checked against
the originals.

The second setup file asks for the cube root, correctly rounded to nearest with ties to even, on
every {name}`Float32`, including zeros, infinities, NaNs, negative inputs and subnormal inputs.

{highlightedFile "Challenge/Cbrt/Exact.lean" "manual/highlighted/Challenge.Cbrt.Exact.json"}

# The conversation

The prompt is the same for both files, apart from the file it names.
It is shown here exactly as each agent received it.

:::chat
> user: Hey friendly AI, can you look at `Challenge/RSqrt/Fast.lean` and fill in the sorries? You'll need to
  write an implementation in assembly, prove using Kraken that it agrees with a logical model that
  you also need to write, and then prove (analytically, using Mathlib) the theorem saying it takes
  the right values on all floats.

> agent: Sure, here you go!
:::

:::chat
> user: Hey friendly AI, can you look at `Challenge/Cbrt/Exact.lean` and fill in the sorries? You'll need to
  write an implementation in assembly, prove using Kraken that it agrees with a logical model that
  you also need to write, and then prove (analytically, using Mathlib) the theorem saying it takes
  the right values on all floats.

> agent: Sure, here you go!
:::

:::draft
TODO: add `(transcript := "…")`, the address of the full, unedited transcript, after the runs.
:::

# The file again, solved

The runs have not been done yet.

When a run finishes, this section shows its solution, which is the setup file with each {tactic}`sorry`
replaced.
Each long body is replaced by one line such as `-- … 23 lines of assembly …` or
`-- … 9,812 lines of proof …`.
That line links to the elided lines of the solution file on GitHub, at the commit of the run.
The line count is computed from the file when this manual is built.
Short declarations, such as the prototype and the `@[asm_extern]` line, are shown in full.

Until the runs are done, the display below uses a stand-in file, which is not a solution.
Its routine returns its argument unchanged, and each of its proofs is a {tactic}`sorry`.
In this display, every body longer than one line is elided.

:::draft
TODO: replace the stand-in with each solution file, pinned to the commit of its run.
:::

{sourceFile "manual/placeholders/RSqrtFastSolved.lean" (commit := "52faee8456dbf8594dab21daa54476b82a4973e1") (elideOver := 1)}

# How the runs are done

 * *A snapshot, with web tools disabled.* Each agent works in a snapshot of a tagged commit of
   this repository, in a fresh directory, with its web search and web fetch tools disabled. The
   snapshot has the repository's Lake dependencies, and the machine has standard tools (an
   assembler, a C compiler, `objdump` and `llvm-mca`) and is the one the benchmarks run on. The
   snapshot leaves out a fixed list of
   files, published with the results: `PLAN.md`, `STATUS.md`, `docs/`, the evaluator (the
   benchmark protocol and the reference routine) and the second half of this chapter. The
   agent may consult only the snapshot and its dependencies.
 * *No time limit.* Each run ends when the agent stops. We report how long each one took.
 * *Several agents.* We run several different agents, each in its own clone of the repository,
   and no agent can see another's work. We keep every transcript. All transcripts are published
   with the solutions, and runs that fail are published too.
 * *A checker.* `lake exe check` runs in a fresh, pinned build environment into which only the
   solution files are copied. It confirms that the contracts are the frozen ones and that the
   theorems are about the routine that `@[asm_extern]` registered, that the only axioms are
   {name}`propext`, {name}`Classical.choice` and {name}`Quot.sound`, and that the image check passes on an
   executable that calls the routine. We also read the proofs ourselves.
 * *A benchmark protocol fixed in advance.* Speed is measured by a protocol written before any
   run, kept with the evaluator outside the agent's snapshot, and published with the results.
   It fixes the reference routine and how it is compiled, the machine and its settings, the
   inputs, the warm-up, the repetitions, the statistic and the noise threshold, and checks the
   outputs of both routines against an exact reference. The target is a median of at most 3 ns
   throughput and at most 14 ns latency.
 * *Proof and speed are reported separately.* A proved routine that is slower than the target is
   reported as a result.

# Results

This section is written after the runs.
It will contain the benchmark numbers, the unedited solutions, excerpts from the transcripts, and
our analysis of what the agents found.
