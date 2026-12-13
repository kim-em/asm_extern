# Pinned dependencies

Every dependency pinned to a branch or an unmerged commit has a row here, and the `require` that
pins it carries a `-- TRACKING:` comment pointing back to this file (`grep -rn TRACKING` finds them
all). A dependency bump is its own PR and updates this table in the same commit.

| Dependency | Pinned to | Waiting on | Switch to | Status |
|---|---|---|---|---|
| Kraken | `kim-em/kraken` `bump/v4.37.0-rc2` @ `75260379d082e8ceb7d87a13bfc7427e9c615609` | [AeneasVerif/kraken#359](https://github.com/AeneasVerif/kraken/pull/359) | AeneasVerif `main` at the merge commit | in use (`lakefile.lean`) |
| Kraken SSE scalar | `kim-em/kraken` `x64-sse-scalar` (to be pushed) | upstream PR, to be opened | AeneasVerif `main` | not yet required (milestone 5) |
| X86Float, module system | `kim-em/lean-x86-float` branch (to be pushed) | PR, to be opened | `main` / a tag | not yet required (milestone 5) |
| Mathlib (`mathlib/`, `examples/`) | `v4.37.0-rc2` tag | — | next toolchain tag | not yet required (milestone 6) |

Note: the pinned Kraken#359 revision predates some SIMD instruction support that is present in
AeneasVerif `main` (for example, `vpxor` does not parse). This has no effect on the scalar examples.

The Lean toolchain is pinned in `lean-toolchain` to `leanprover/lean4:v4.37.0-rc2`.
