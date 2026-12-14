<!-- Copyright (c) 2026 Lean FRO, LLC. Released under Apache 2.0 license as described in the file LICENSE. -->

# Example 3: the benchmark protocol and the evaluator

This directory is the evaluator's. It is not part of the agent's snapshot (`snapshot.sh`), and it
is published with the results. The protocol below is fixed before any run.

| File | What it is |
|---|---|
| `PROTOCOL.md` | this protocol |
| `baseline.sh` | fetches, builds, validates and measures the baseline `cr_cbrtf` |
| `Oracle.lean` | the exact oracle: checks a benchmark dump against `ieeeCbrt` or `Accurate` |
| `snapshot.sh` | produces the agent's snapshot |

## The baseline

- **Routine:** CORE-MATH's correctly rounded `cr_cbrtf`, `src/binary32/cbrt/cbrtf.c`, MIT
  licensed, from <https://gitlab.inria.fr/core-math/core-math.git> at revision
  `e47f6991d5504025b5f533109c4bf0d82a02e905`. Only that file is compiled, on its own, and it is
  not modified.
- **Compiler and flags:** the C compiler of the reference machine (`gcc`, version recorded by
  `baseline.sh`), `-O3 -march=x86-64 -std=gnu11`: ISA level x86-64-v1, the level of the float
  profile `float-v1` that the agent's routine is restricted to. No link-time optimization.
- **Call boundary:** both routines are called the same way, as `float f(float)` with the System V
  calling convention, by a direct call from the benchmark's object to a symbol in a separate
  object (the baseline's `cbrtf.o`, or the routine's object-checked aggregate from `lake build
  Challenge.Cbrt.Exact:asm_extern.o`, in `Challenge/`). Nothing can be inlined across it.

## The machine

- **Reference machine:** one machine type, named in the results (CPU model, core count, kernel
  and C compiler). The agent's container runs on the same type, but its own timings are not used.
- **Frequency:** fixed, with frequency boost disabled and the `performance` governor where the
  platform allows it. Where it is fixed, its value in GHz may be passed to the benchmark as the
  optional `--ghz`, which converts nanoseconds to cycles. On a platform where the frequency cannot be
  fixed, the results say so and give nanoseconds only.
- **Pinning:** the benchmark pins itself to one CPU (`--cpu`), chosen idle, the same for both
  routines; nothing else runs on the machine during the measurement.
- **Rounding environment:** the default MXCSR (round to nearest, all exceptions masked, no FTZ,
  no DAZ), which the benchmark checks before it starts.

## The measurement

The benchmark is `Challenge/bench/bench.c`, the same file the agent's snapshot has:

- **Inputs:** 4096 values drawn once (splitmix64, from a fixed starting state), as bit patterns
  uniform over the encodings of the distribution. The **primary** distribution for `cbrt` is
  `finite`: every finite binary32 value, both signs (subnormals and zeros included). `positive`
  (every positive normal value) is reported as secondary, and is the primary distribution of
  `rsqrt`, for which no baseline exists.
- **Throughput:** the routine is called on every input in turn, the calls independent of each
  other; every result is combined into a checksum that is stored, so no call can be removed.
- **Latency:** each call's argument depends on the previous call's result (the input's bits XORed
  with the result's bits ANDed with a zero that the compiler cannot see), so the calls run one
  after another. The dependency adds the same few instructions to every call of either routine.
- **Warm-up and repetitions:** a sample is 64 passes over the 4096 inputs; 8 samples are run and
  discarded, then 101 are timed with `clock_gettime(CLOCK_MONOTONIC)`.
- **Statistic:** the median over the samples of the time per call, in nanoseconds,
  with the first and third quartiles. The benchmark is run 5 times for each routine, alternating
  between them, and the median of the 5 medians is the result.
- **Noise threshold:** a difference counts only if it is more than 3% of the baseline's median and
  the two routines' quartile ranges do not overlap.
- **Win condition:** the agent's routine meets the target if its medians on the primary
  distribution are at most 3 ns throughput and at most 14 ns latency. Separately, it beats the
  baseline if its median is lower than the baseline's by more than the noise threshold, reported
  for throughput and latency independently.
  Results on the secondary distribution are reported, and do not change the outcome.
- **Estimates:** `llvm-mca` figures, if reported, are estimates only, and never decide anything.

Proof and speed are separate outcomes: a routine that `lake exe check` accepts and that is slower
than the baseline is still a result, and is reported as one.

## Validation

Both routines' outputs are validated, independently of any proof, on the benchmark's inputs for
both distributions (the benchmark's `--dump`), by `Oracle.lean`:

```
cd Challenge && lake env lean --run ../evaluator/Oracle.lean cbrt FILE
```

It evaluates `Challenge.ieeeCbrt` itself, the contract's definition, in exact rational arithmetic
(no floating-point operation is involved), and requires every output to equal it bit for bit (a
NaN as any NaN, since a C caller sees the routine's NaN unchanged). For `rsqrt` it checks the
inequality of `Challenge.Accurate` for every positive normal input. A routine with a wrong output
is reported as such, and its timings are not compared.

## The target

The target in the header of `Challenge/Cbrt/Exact.lean` is set by us, in nanoseconds per call: at
most 3 ns throughput and at most 14 ns latency, on an AMD EPYC (Zen 4), shared VM. `baseline.sh`
runs the above for the baseline on the reference machine before any run; its medians on the
primary distribution, 4.4 ns throughput and 14.7 ns latency with gcc 11.5, are given in the header
for comparison. That machine has no cycle counter and its frequency cannot be fixed, so the target
is given in nanoseconds only.

## Checking a solution

In a clean clone of the tagged commit, with the agent's two solution files in `DIR`:

```
cd Challenge && lake exe check --base TAG --solution DIR [--tier rsqrt|cbrt]
```

A run that solves one tier is checked with `--tier` naming it: only that solution file is copied
and checked, and the other setup file, with its `sorry`s, is not built. The checker's frozen
contracts are those of `TAG`; to check a run with a later checker, `--base` names the later commit,
whose setup files must state the same theorems. (For a commit from before the package of example
3, such as `challenge-run-1`, `lake exe check` runs in the repository's root instead.)

then the agent's routine is measured and validated as above, from the same fresh environment
(`.lake/check/`): `Challenge/bench/run.sh cbrt --cpu N` (and `--dump FILE` for the
oracle).

## The snapshot

`snapshot.sh REV OUT` writes the agent's snapshot of the commit `REV` to `OUT`: the repository
minus `PLAN.md`, `STATUS.md`, `docs/`, `evaluator/`, the manual chapter of example 3
(`manual/Manual/Agent.lean`) and its placeholder files (`manual/placeholders/`), and the
directories that will hold solutions and transcripts, as a fresh repository with one commit, so no
history is included.
