# Example 3: the challenge

These are the files of example 3: an inverse square root and a correctly rounded cube root, each to
be written in x86-64 assembly behind `@[asm_extern]` and proved.

This directory is also a Lake package (`lakefile.lean`): example 3 needs Mathlib, which the
`asm_extern` library does not require, so everything here is built by running `lake` in this
directory. The package requires `asm_extern` (`..`) and the Mathlib package `asm_extern_mathlib`
(`../mathlib`), and shares the latter's dependency checkouts, `../mathlib/.lake/packages`. Its
modules are named after their files from the repository's root, so `Challenge.RSqrt.Fast` is
`Challenge/RSqrt/Fast.lean`.

| File | What it is |
|---|---|
| [`ContractReal.lean`](ContractReal.lean) | the statements over the reals as definitions, `ChallengeReal.ieeeCbrt` and `ChallengeReal.Accurate`, and their equivalence with the rational forms |
| [`Value.lean`](Value.lean) | the bit fields of a `Float32`; `Float32.toRat?`, its exact value; `Float32.isFiniteBits`; `Float32.isPositiveNormal` |
| [`Round.lean`](Round.lean) | `roundNearestEvenCut`: a real number, given by its rational cuts, rounded to nearest binary32 with ties to even |
| [`Contract.lean`](Contract.lean) | the cube root and the accuracy bound in exact rational arithmetic, `ieeeCbrt` and `Accurate`, which the evaluator's oracle computes with |
| [`Bridge.lean`](Bridge.lean) | the rational definitions agree with `Float32.toReal` and `Real.toNearestFloat32` (`../mathlib/MathlibFloat`) |
| [`RSqrt/Fast.lean`](RSqrt/Fast.lean) | the setup file of the inverse square root |
| [`Cbrt/Exact.lean`](Cbrt/Exact.lean) | the setup file of the cube root |
| [`Main.lean`](Main.lean) | an executable that calls both routines, for the linked-image check; [`MainRSqrt.lean`](MainRSqrt.lean) and [`MainCbrt.lean`](MainCbrt.lean) call one, for a single tier; [`Probe.lean`](Probe.lean) compares a routine with its prototype |
| [`Check.lean`](Check.lean) | the checker, `lake exe check`, with the frozen statements |
| [`bench/`](bench/bench.c) | the benchmark, `bench/run.sh cbrt` or `bench/run.sh rsqrt` |

The setup files import only the library, MathlibFloat and Mathlib, and each theorem states its
property in full: the accuracy and the instruction rules of `rsqrt`, and the correctly rounded value,
the absence of calls and the data size of `cbrt`. The checker compares each statement with its frozen
copy, in `Check.lean`: a solution must not change them. It also requires every `sorry` filled in and
no axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and checks the code size of `cbrt`
on the linked image. The rational files (`Value.lean`, `Round.lean`, `Contract.lean`) state the cube
root and the accuracy bound in exact rational arithmetic, since every finite binary32 is a rational
number, and `Bridge.lean` and `ContractReal.lean` prove them equal to the statements over the reals.
Each ends with sanity checks on concrete values.

The setup files do not build until every `sorry` is filled in, so they are not part of the default
`lake build`: `lake build Challenge.RSqrt.Fast` and `lake build Challenge.Cbrt.Exact` build them.
`lake exe check` checks a solution in a fresh environment, into which only the two setup files are
copied, and `lake exe check --fixture` checks the completed fixture of `tests/challenge/` (routines
that are not solutions, proved against relaxed statements). With `--tier rsqrt` or `--tier cbrt`,
only that tier's solution file is copied and checked, and the other setup file is not built.
