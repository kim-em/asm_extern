# Example 3: the contract definitions

These are the frozen definitions of example 3, owned by the checker. A solution must not change
them; the checker uses its own copies.

They are stated in exact rational arithmetic, without Mathlib: every finite binary32 is a rational
number. A later version restates them with real numbers.

| File | What it defines |
|---|---|
| [`Value.lean`](Value.lean) | the bit fields of a `Float32`; `Float32.toRat?`, its exact value; `Float32.isFiniteBits`; `Float32.isPositiveNormal` |
| [`Round.lean`](Round.lean) | `roundNearestEvenCut`: a real number, given by its rational cuts, rounded to nearest binary32 with ties to even |
| [`Contract.lean`](Contract.lean) | `ieeeCbrt`, the correctly rounded cube root; `Accurate`; `Frugal` (a placeholder until milestone 5) |

Each file ends with sanity checks on concrete encodings, proved by `decide`.
