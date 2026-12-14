# Example 3: the challenge

These are the files of example 3: an inverse square root and a correctly rounded cube root, each to
be written in x86-64 assembly behind `@[asm_extern]` and proved.

| File | What it is |
|---|---|
| [`Value.lean`](Value.lean) | the bit fields of a `Float32`; `Float32.toRat?`, its exact value; `Float32.isFiniteBits`; `Float32.isPositiveNormal` |
| [`Round.lean`](Round.lean) | `roundNearestEvenCut`: a real number, given by its rational cuts, rounded to nearest binary32 with ties to even |
| [`Contract.lean`](Contract.lean) | `ieeeCbrt`, the correctly rounded cube root; `Accurate`; `Frugal` |
| [`RSqrt/Fast.lean`](RSqrt/Fast.lean) | the setup file of the inverse square root |
| [`Cbrt/Exact.lean`](Cbrt/Exact.lean) | the setup file of the cube root |
| [`Main.lean`](Main.lean) | an executable that calls both routines, for the linked-image check; [`MainRSqrt.lean`](MainRSqrt.lean) and [`MainCbrt.lean`](MainCbrt.lean) call one, for a single tier; [`Probe.lean`](Probe.lean) compares a routine with its prototype |
| [`Check.lean`](Check.lean) | the checker, `lake exe check` |
| [`bench/`](bench/bench.c) | the benchmark, `bench/run.sh cbrt` or `bench/run.sh rsqrt` |

`Value.lean`, `Round.lean` and `Contract.lean` are the frozen definitions, owned by the checker. A
solution must not change them; the checker uses its own copies. They are stated in exact rational
arithmetic, without Mathlib: every finite binary32 is a rational number. A later version restates
them with real numbers. Each ends with sanity checks on concrete encodings, proved by `decide`.

The setup files do not build until every `sorry` is filled in, so they are not part of the default
`lake build`: `lake build Challenge.RSqrt.Fast` and `lake build Challenge.Cbrt.Exact` build them.
`lake exe check` checks a solution in a fresh environment, into which only the two setup files are
copied, and `lake exe check --fixture` checks the completed fixture of `tests/challenge/` (routines
that are not solutions, proved against relaxed statements). With `--tier rsqrt` or `--tier cbrt`,
only that tier's solution file is copied and checked, and the other setup file is not built.
