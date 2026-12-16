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
| Kraken | `kim-em/kraken` `asm-external/instruction-classes-v4.37.0` @ `5168790bad678570d566a25081e04ffe1d756fcb` | [AeneasVerif/kraken#359](https://github.com/AeneasVerif/kraken/pull/359) (toolchain bump to `v4.37.0-rc2`), [#360](https://github.com/AeneasVerif/kraken/pull/360) (`kstep` on immediate shift counts), [#361](https://github.com/AeneasVerif/kraken/pull/361) (tabs in assembly sources), and [#363](https://github.com/AeneasVerif/kraken/pull/363) (scalar SSE/SSE2 moves, arithmetic, comparisons and conversions; `kim-em/kraken` `x64-sse-scalar-upstream` @ `28e24c3d7`) | AeneasVerif `main` at a commit containing all four | in use (`lakefile.lean`) |
| hardwarefloat (formerly X86Float) | `kim-em/lean-hardware-float` `x86float-v4.37.0` @ `3fe1b4d66a09d1aa000561f93d3159daa9de801e` (`6e4f0bc` on `main`, with the toolchain bumped to `v4.37.0`; module system), required by Kraken under its old package name `x86float` | Kraken's SSE scalar branch upstream; then a bump past the rename to `hardwarefloat` (`7af43c2`), in Kraken and here together | a tag of `kim-em/lean-hardware-float` | required through Kraken, not directly (requiring it under both names would install two copies); no PR to track: it moves with the Kraken pin |
| Kraken's `kstep` simp set on the SSE semantics | `@[kstep]` on `AvxOperation.interp`, `AvxRegOrMem.interp`, `AvxRegOrMem.interpScalar`, `MachineData.sseScalar`, `MachineData.setAvxLegacy`, `MachineData.setAvxLegacyReg`, `RegZmms.get` and `RegZmms.setLegacy`, in `kim-em/kraken` `combined/asm-external-open-premises` @ `7547a0fa45b0447f2cf670a8330fd173eec77136`, and so in the pin | no upstream PR yet (it belongs with AeneasVerif/kraken PR 363, the SSE scalar branch) | AeneasVerif `main` | fork only, through the Kraken pin; the commit is on the combined branch only, so a switch to AeneasVerif `main` needs it upstream first |
| Kraken `kstep` on spec lemmas that leave premises open | `kim-em/kraken` `combined/asm-external-open-premises` @ `7e0af1a` (commits `17cf15e` and `7e0af1a`), and so in the pin | no upstream PR yet | AeneasVerif `main` | fork only, through the Kraken pin |
| Kraken `Program.instructions` and classes of instructions | `kim-em/kraken` `asm-external/instruction-classes` @ `7cc2c7c017ac343ec6c0b58e3330b9f7f55db6e2`, and so in the pin (`asm-external/instruction-classes-v4.37.0`) | no upstream PR yet | AeneasVerif `main` | fork only, the Kraken pin; unused, and dropped at the next pin bump |
| Mathlib (`mathlib/` and `Challenge/` only) | `leanprover-community/mathlib4` tag `v4.37.0` @ `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` | — | the next toolchain tag | required at a release tag by `mathlib/lakefile.lean`, with its own `mathlib/lake-manifest.json`, and through it by `Challenge/lakefile.lean`, which shares the checkouts in `mathlib/.lake/packages` (`packagesDir`); moves with `lean-toolchain`, no PR to track. The root package does not require it |
| Kraken `kstep` on let-bound literals (immediate shift counts) | `kim-em/kraken` `x64-kstep-shift-count` @ `15a0438e3cf339793ca2367e34a0191f13d76ea9` | [AeneasVerif/kraken#360](https://github.com/AeneasVerif/kraken/pull/360) (draft) | AeneasVerif `main` | in use, through the Kraken pin (`combined/asm-external` merges it; `lakefile.lean`) |
| Kraken parser: tabs as spaces | `kim-em/kraken` `x64-parser-tabs` @ `802f4d8ca7708067f79b8123737fc0f9bb849248` | [AeneasVerif/kraken#361](https://github.com/AeneasVerif/kraken/pull/361) (draft) | AeneasVerif `main` | in use, through the Kraken pin (`combined/asm-external` merges it; `lakefile.lean`) |
| Kraken SSE/SSE2 scalar instructions | `kim-em/kraken` `x64-sse-scalar-upstream` @ `28e24c3d7594c632e82ae07afa0750c90d1cf952` | [AeneasVerif/kraken#363](https://github.com/AeneasVerif/kraken/pull/363) (draft) | AeneasVerif `main` | in use, through the Kraken pin (`combined/asm-external` is based on it; `lakefile.lean`) |
| Kraken parser: `stripDirectivesStrict` | `kim-em/kraken` `parser-strict-directives` @ `5fbc04adc56a0d754cbd4d04fcfb25ae780780cd` | [AeneasVerif/kraken#362](https://github.com/AeneasVerif/kraken/pull/362) (draft) | AeneasVerif `main` | not yet depended on |

The combined branch is `x64-sse-scalar-upstream` (#363, which is based on #359) with #360 and #361 merged in,
plus one commit that points the `x86float` requirement at the repository's new URL. The branch
`combined/asm-external-open-premises` is `combined/asm-external` (`26491e4ee`) plus two commits of
ours with no upstream PR: when a spec lemma (`load_sep`, `store_sep`) leaves its premises to the
user, `kstep` normalizes the main goal before returning it, so that no `require_access` is left at
its head, with a regression example in `Kraken/X64/Examples/Memory.lean`. The
branch `asm-external/instruction-classes` is that branch plus one more commit of ours:
`Program.instructions` and Boolean classes of instructions (`Instr.isDivision`, `isSquareRoot`,
`isCall`, `isRet`, `accessesMemory`), in `Kraken/X64/Instructions.lean`. Nothing here uses them;
the commit is dropped at the next pin bump. Note: #359 predates some SIMD instruction support that
is present in AeneasVerif `main` (for example, `vpxor` does not parse). This has no effect on the scalar examples. The pinned
branch `asm-external/instruction-classes-v4.37.0` is `asm-external/instruction-classes` (`7cc2c7c01`)
plus the toolchain bump to `v4.37.0` (the same change as
[AeneasVerif/kraken#369](https://github.com/AeneasVerif/kraken/pull/369), merged) and one commit
that requires `x86float` at `3fe1b4d`.

The Lean toolchain is pinned in `lean-toolchain` to `leanprover/lean4:v4.37.0`.
