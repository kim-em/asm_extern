# Pinned dependencies

Every dependency pinned to a branch or an unmerged commit has a row here, and the `require` that
pins it carries a `-- TRACKING:` comment pointing back to this file (`grep -rn TRACKING` finds them
all). A dependency bump is its own PR and updates this table in the same commit.

The weekly dependency-tracking job (`.github/workflows/tracking.yml`, logic in
`scripts/tracking.py`) reads this table and the breadcrumbs. A row whose Status starts with
"in use" is tracked: its breadcrumb must exist, and the PR in "Waiting on" is queried each week.
Once that PR is merged or closed, the job opens an issue "Switch dependency X back to main" (or
updates the one it opened before). A row whose Status starts with "fork only" is a change of ours
in a pinned fork with no upstream PR yet; it names no PR and is not queried, and it moves to
"in use" once its upstream PR exists. Rows with any other status are skipped, including the draft
upstream PRs below that nothing pins yet ("not yet depended on"). Every PR runs the job in dry-run
mode, which also fails if the table and the breadcrumbs disagree.

| Dependency | Pinned to | Waiting on | Switch to | Status |
|---|---|---|---|---|
| Kraken | `kim-em/kraken` `asm-external/combined` @ `c14249854a62efbb8bd149cf5e38c17c8aeee07d` (the Lean v4.38.0-rc1 commits and hardwarefloat at its `v4.38.0-rc1` tag, then external labels and `CallSpec2` for in-place routines, for asm_extern milestone 13: the fork-only row below) | [AeneasVerif/kraken#360](https://github.com/AeneasVerif/kraken/pull/360) (`kstep` on immediate shift counts), [#363](https://github.com/AeneasVerif/kraken/pull/363) (scalar SSE/SSE2 instructions and the `kstep` simp set on the SSE semantics; `kim-em/kraken` `x64-sse-scalar-upstream` @ `3c943b5e7`) and [#380](https://github.com/AeneasVerif/kraken/pull/380) (`kstep` on spec lemmas that leave premises open), and the fork-only rows below | AeneasVerif `main` at a commit containing all three and the fork-only commits | in use (`lakefile.lean`) |
| hardwarefloat (libraries `IEEEFloat` and `X86Float`) | `kim-em/lean-hardware-float` tag `v4.38.0-rc1` @ `030807f8bd929ce34eda7fadeb0fca2bf5cbc990` (module system), required by Kraken as `hardwarefloat` | Kraken's SSE scalar branch upstream ([AeneasVerif/kraken#363](https://github.com/AeneasVerif/kraken/pull/363), which requires it at `e6127d1`) | the next toolchain tag of `kim-em/lean-hardware-float` | required through Kraken, not directly; no PR to track: it moves with the Kraken pin |
| lean_object_model (library `LeanObjectModel`, the model of Lean objects; part of the trusted base) | `kim-em/lean-object-model` @ `19e5113e574336edee20a361508ab9efb9b3a22c` (on `main`) | — | a later commit of `main` when the model changes | required at a commit of `main` by `lakefile.lean`; no PR to track |
| Mathlib (`mathlib/` and `Challenge/` only) | `leanprover-community/mathlib4` tag `v4.38.0-rc2` @ `3b556f815b813d7d43e156c4ffc2c07abb413ce0` | — | the next toolchain tag | required at a release tag by `mathlib/lakefile.lean`, with its own `mathlib/lake-manifest.json`, and through it by `Challenge/lakefile.lean`, which shares the checkouts in `mathlib/.lake/packages` (`packagesDir`); moves with `lean-toolchain`, no PR to track. The root package does not require it |
| Kraken `kstep` on let-bound literals (immediate shift counts) | `kim-em/kraken` `x64-kstep-shift-count` @ `a24d877029a301de90e93bb918356931200f0779` | [AeneasVerif/kraken#360](https://github.com/AeneasVerif/kraken/pull/360) (draft) | AeneasVerif `main` | in use, through the Kraken pin (`asm-external/combined` merges it; `lakefile.lean`) |
| Kraken SSE/SSE2 scalar instructions, with `@[kstep]` on the SSE semantics | `kim-em/kraken` `x64-sse-scalar-upstream` @ `3c943b5e7` | [AeneasVerif/kraken#363](https://github.com/AeneasVerif/kraken/pull/363) (draft) | AeneasVerif `main` | in use, through the Kraken pin (`asm-external/combined` is based on it; `lakefile.lean`) |
| Kraken `kstep` on spec lemmas that leave premises open | `kim-em/kraken` `kstep-open-premises` @ `80bfa0916` | [AeneasVerif/kraken#380](https://github.com/AeneasVerif/kraken/pull/380) | AeneasVerif `main` | in use, through the Kraken pin (`asm-external/combined` merges it; `lakefile.lean`) |
| Kraken SSE/SSE2 packed bitwise instructions (`andps`, `andpd`, `andnps`, `andnpd`, `orps`, `orpd`, `xorps`, `xorpd`) | `kim-em/kraken` `asm-external/combined` @ `00410da85` (`x64-sse-bitwise` @ `76143e92b`, ported onto #363), and so in the pin | no upstream PR yet (AeneasVerif/kraken PR 350, merged, has only the integer forms `pand`, `pandn`, `por`, `pxor`) | AeneasVerif `main` | fork only, through the Kraken pin (the profile admits the `ps` and `pd` forms between registers) |
| Kraken `bsf`/`bsr` with a zero source: the upper half of a 32-bit destination kept or cleared | `kim-em/kraken` `asm-external/combined` @ `cfddfbf9e` (`x64-bit-scan-zero` @ `e30d2e780`), and so in the pin | no upstream PR yet | AeneasVerif `main` | fork only, through the Kraken pin (the profile's `bsf` and `bsr` rows rely on it) |
| Kraken `pcmpeqb` and `pmovmskb` | `kim-em/kraken` `asm-external/combined` @ `fbec84d06` (`x64-sse2-byte-scan` @ `6ad06fa07`), and so in the pin | no upstream PR yet | AeneasVerif `main` | fork only, through the Kraken pin (the profile's `pcmpeqb` and `pmovmskb` rows rely on it) |
| Kraken external labels (`labelsWith`, `stepWith`, `step1With`) and the two-exit `CallSpec2`, for in-place routines | `kim-em/kraken` `asm-external/combined` @ `c14249854` (`m13-external-labels` @ `9e645d7`), and so in the pin | no upstream PR yet | AeneasVerif `main` | fork only, through the Kraken pin (asm_extern milestone 13 will use it; nothing uses it yet) |
| Kraken parser: `stripDirectivesStrict` | `kim-em/kraken` `parser-strict-directives` @ `5fbc04adc56a0d754cbd4d04fcfb25ae780780cd` | [AeneasVerif/kraken#362](https://github.com/AeneasVerif/kraken/pull/362) (draft) | AeneasVerif `main` | not yet depended on |

The pinned branch `asm-external/combined` is `x64-sse-scalar-upstream` (#363, on Lean
`v4.37.0-rc2`) with `kstep-open-premises` (#380) merged in, which brings AeneasVerif `main` with it
(the toolchain bump to `v4.37.0`,
[AeneasVerif/kraken#369](https://github.com/AeneasVerif/kraken/pull/369), and the parser's tabs
as spaces,
[AeneasVerif/kraken#361](https://github.com/AeneasVerif/kraken/pull/361), both merged), then
`x64-kstep-shift-count` (#360) merged in, and four commits of ours: the packed bitwise
instructions (ported from `x64-sse-bitwise`: AeneasVerif `main` has meanwhile added `pand`, `pandn`,
`por` and `pxor`, so the port adds only the `ps` and `pd` forms, sharing their semantics), the
`bsf`/`bsr` and the `pcmpeqb`/`pmovmskb` commits (cherry-picked from `x64-bit-scan-zero` and
`x64-sse2-byte-scan`), and `2ce557656`, which drops the manual unfolding from
`Examples.X64.SipRound` (added to AeneasVerif `main` in #327) now that #360 lets `kstep` step the
immediate `rolq` itself. The last one belongs with #360 once it is updated to AeneasVerif `main`.

The Lean toolchain is pinned in `lean-toolchain` to `leanprover/lean4:v4.38.0-rc2`.
