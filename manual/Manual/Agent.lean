/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual
import Manual.Imports
import Manual.Chat
import Manual.SourceFile
import Manual.Excerpt

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Manual.Chat Manual.SourceFile Manual.Excerpt

#doc (Manual) "Programming languages are dead. Long live Lean + Assembly" =>
%%%
tag := "agent"
file := "agent"
%%%

```lean -show
open Kraken.X64 Kraken.X64.Stack AsmExtern
```

The assembly in {ref "examples"}[Examples] was written by hand or by a C compiler.

The real point of `@[asm_extern]` is that it serves as a goal for your AI agent.

We can write the logical model of a function in Lean, and then leave it to the agent to generate efficient assembly,
and prove that it is correct (perhaps also subject to benchmarking constraints).

But more ambitiously, we even allow the agent to write the logical version,
constrained by some Lean statements providing a specification. The agent has to chose a logical implementation, show that it satisfies the specification,
generate hand-tuned assembly code, 
and then prove that its assembly code matches the Lean code!

We'll demonstrate this approach by asking for the AI to solve two versions of this problem:
* an inverse square root on {name}`Float32`, accurate to a stated relative error on every positive normal input, in a short program using only "basic" instructions, and
* a cube root on {name}`Float32`, correctly rounded on every input, that beats the "state of the art" implementations in standard libraries.

# Asking an AI for optimized assembly

Here's the first challenge:

{highlightedFile "Challenge/RSqrt/Fast.lean" "manual/highlighted/Challenge.RSqrt.Fast.json"}

:::chat (transcript := "transcripts/claude-rsqrt-1.html")
> user: Hey friendly AI, can you look at `Challenge/RSqrt/Fast.lean` and fill in the sorries? You'll need to
  pick a logical model in Lean, 
  write an implementation in assembly, prove using Kraken that these agree,
  and then prove (analytically, using Mathlib) the theorem saying it has small enough relative error on all positive inputs.

> thinking:

> agent: 0x5f3759df
:::

Now, if you're following along at home, it might not surprise you that the AI basically rediscovers the
`// evil floating point bit level hacking` trick made famous by [Quake III](https://github.com/id-Software/Quake-III-Arena/blob/master/code/game/q_math.c#L552-L572), although it picks a slightly different `// what the fuck?` magic constant!

```leanExcerpt "asm"
def rsqrt.prog : Program := ⸨prog|
-- ANCHOR: asm
rsqrt:
  movl $0x00800000, %eax
  movd %eax, %xmm1
  maxss %xmm1, %xmm0          -- x' = max(x, 2^-126)
  movd %xmm0, %eax
  shrl $1, %eax
  movl $0xdf0b3a00, %ecx
  subl %eax, %ecx
  movd %ecx, %xmm1            -- z = -y0, y0 = bits⁻¹(0x5f0b3a00 - bits(x')/2)
  mulss %xmm1, %xmm0
  mulss %xmm1, %xmm0
  movl $0x3ff20c00, %eax
  movd %eax, %xmm2
  subss %xmm2, %xmm0
  mulss %xmm1, %xmm0          -- y = y0 (A - x' y0²)
  ret
-- ANCHOR_END: asm
⸩
```

The second challenge asks for the cube root, correctly rounded to nearest with ties to even, on
every `Float32`: zeros, infinities, NaNs, negative and subnormal inputs included.

{highlightedFile "Challenge/Cbrt/Exact.lean" "manual/highlighted/Challenge.Cbrt.Exact.json"}

:::chat (transcript := "transcripts/claude-cbrt-1b.html")
> user: Now try `Challenge/Cbrt/Exact.lean`.

> thinking:

> agent: 🏎️
:::


[This one](https://github.com/kim-em/asm_extern/blob/main/manual/solutions/CbrtExact.lean#L265-L473) is pretty impressive. We've told the agent it has to hit some performance targets: 3ns throughput and 14ns latency,
and it successfully does this. This means it handily beats the "state of the art" routine `cr_cbrtf` from CORE-MATH (shipped as `cbrtf` in glibc 2.41),
which comes in at about 4.5ns throughput and 15ns latency.

# How the runs are done

Each agent works alone in a snapshot of a tagged commit of this repository, with web search and
fetch disabled, on the benchmark machine (an AMD EPYC (Zen 4), shared VM). The snapshot leaves out
the plans, the design notes, the benchmark protocol and the rest of this chapter. There is no time
limit.

`lake exe check` copies only the solution files into a fresh, pinned build, and checks that the
contracts are the frozen ones, that the theorems are about the routine `@[asm_extern]` registered,
that only the standard axioms are used, and that the image check passes. We also read the proofs.
The benchmark protocol (reference routine, inputs, repetitions, statistic) was fixed before the
runs, and also checks outputs against an exact reference.

# Results
%%%
tag := "agent-results"
%%%

The solutions shown are by Claude (Opus 5.5). The cube root and `cr_cbrtf` were timed in the same
interleaved rounds; ranges are over rounds.

:::table +header
*
  * Routine
  * Size
  * Throughput
  * Latency
  * Agent time
*
  * `rsqrt`
  * 15 instructions, 56 bytes
  * 1.893 ns
  * 9.93 ns
  * 31 minutes
*
  * `cbrt`
  * 179 instructions, 837 + 64 bytes
  * 2.78–2.98 ns
  * 13.55–13.57 ns
  * about 5 hours
:::

In those rounds `cr_cbrtf` took 4.41–4.98 ns throughput and 14.75–15.29 ns latency.

Codex (GPT-6.2) also solved both, with similar speed but its cube root just missing the latency
target.
The runs used an earlier version of the setup files, with contracts over the rationals; we ported
both solutions to the real-number contracts shown above without changing the assembly.

# The inverse square root


Compared with Quake III, the agent folds the factor one half of the Newton step into the guess, so the step is
`y₀ (A - x y₀²)` with `A = 15491/8192`, and sets the sign bit of the constant so the guess comes out
negated, which saves a negation. The `maxss` clamp sends NaN, negative, zero and subnormal inputs
to `2⁻¹²⁶` without a branch. The worst relative error is 0.00088, half the allowed 0.00176.

The spec in [the solution](https://github.com/kim-em/asm_extern/blob/main/manual/solutions/RSqrtFast.lean) is one `kstep` run over the 15 instructions. The accuracy proof has three parts: the guess,
checked by the kernel on 128 cells of each of its three linear pieces; the Newton step, a bound on
the cubic `t (A - t)²`; and the four roundings.

# The cube root

A fast path of 46 instructions handles almost every input:

 * the same kind of integer guess, in 64 bits, gives a binary64 `V ≈ x^(-1/3)`;
 * a degree-7 correction in `z = V³x`, a linear factor times three independent quadratics that run
   in parallel, gives `∛x` with relative error below `2⁻³⁴`;
 * if the 29 bits dropped by the conversion to binary32 are not too close to a midpoint,
   `cvtsd2ss` rounds correctly and the routine returns.

Everything else, including zero, subnormal, infinite and NaN inputs, goes to an exact integer path
that computes `⌊∛n⌋` and corrects it by comparing 128-bit cubes.

The agent's own proof was a single 3,066-line file that raised `maxHeartbeats` and `maxRecDepth`
13 times, so we restructured it to follow the routine's blocks. The model is split to match the program,
`cbrtBits b = (fast b).getD (exact b)`, with one piece per block, and each block has its own spec,
composed into the body spec. The numerical analysis (the polynomial error bound, checked by the
kernel over 64 subintervals, the guess bound, the roundings, and the proof that the model equals
`ieeeCbrt`) lives in modules that never see the machine.
The result builds in 40 seconds at the default limits.
