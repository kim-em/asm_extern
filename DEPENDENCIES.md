# Pinned dependencies

Every dependency pinned to a branch or an unmerged commit has a row here, and the `require` that
pins it carries a `-- TRACKING:` comment pointing back to this file (`grep -rn TRACKING` finds them
all). A dependency bump is its own PR and updates this table in the same commit.

The weekly dependency-tracking job (`.github/workflows/tracking.yml`, logic in
`scripts/tracking.py`) reads this table and the breadcrumbs. A row whose Status starts with
"in use" is tracked: its breadcrumb must exist, and the PR in "Waiting on" is queried each week.
Once that PR is merged or closed, the job opens an issue "Switch dependency X back to main" (or
updates the one it opened before). Rows with any other status are skipped, including the draft
upstream PRs below that nothing pins yet ("not yet depended on"). Every PR runs the job in dry-run
mode, which also fails if the table and the breadcrumbs disagree.

| Dependency | Pinned to | Waiting on | Switch to | Status |
|---|---|---|---|---|
| Kraken | `kim-em/kraken` `bump/v4.37.0-rc2` @ `75260379d082e8ceb7d87a13bfc7427e9c615609` | [AeneasVerif/kraken#359](https://github.com/AeneasVerif/kraken/pull/359) | AeneasVerif `main` at the merge commit | in use (`lakefile.lean`) |
| Kraken SSE scalar | `kim-em/kraken` `x64-sse-scalar` (to be pushed) | upstream PR, to be opened | AeneasVerif `main` | not yet required (milestone 5) |
| X86Float, module system | `kim-em/lean-x86-float` branch (to be pushed) | PR, to be opened | `main` / a tag | not yet required (milestone 5) |
| Mathlib (`mathlib/`, `examples/`) | `v4.37.0-rc2` tag | — | next toolchain tag | not yet required (milestone 6) |
| Kraken `kstep` on let-bound literals (immediate shift counts) | `kim-em/kraken` `x64-kstep-shift-count` @ `15a0438e3cf339793ca2367e34a0191f13d76ea9` | [AeneasVerif/kraken#360](https://github.com/AeneasVerif/kraken/pull/360) (draft) | AeneasVerif `main` | not yet depended on |
| Kraken parser: tabs as spaces | `kim-em/kraken` `x64-parser-tabs` @ `802f4d8ca7708067f79b8123737fc0f9bb849248` | [AeneasVerif/kraken#361](https://github.com/AeneasVerif/kraken/pull/361) (draft) | AeneasVerif `main` | not yet depended on |
| Kraken parser: `stripDirectivesStrict` | `kim-em/kraken` `parser-strict-directives` @ `5fbc04adc56a0d754cbd4d04fcfb25ae780780cd` | [AeneasVerif/kraken#362](https://github.com/AeneasVerif/kraken/pull/362) (draft) | AeneasVerif `main` | not yet depended on |

Note: the pinned Kraken#359 revision predates some SIMD instruction support that is present in
AeneasVerif `main` (for example, `vpxor` does not parse). This has no effect on the scalar examples.

The Lean toolchain is pinned in `lean-toolchain` to `leanprover/lean4:v4.37.0-rc2`.
