# Status

See [PLAN.md](PLAN.md) for the full description and acceptance criteria of each milestone.

| # | Milestone | Status |
|---|---|---|
| 0 | Bootstrap | in review |
| 1 | Soundness closure | open; remaining: `USize` (PR 1g). Design note [docs/soundness.md](docs/soundness.md); PRs 1a (bounded, non-vacuous `Implements`), 1b (freeze, subset, certificate, logical replay), 1c (access rule and first-return theorem, in the model), 1d (emitter and object checker) and 1e (reader, correspondence, signature and configuration checks: **object-checked**) merged; PR 1f (image check with the checked link, binding, the SHSTK note, replay bound to the image, override hygiene: **image-checked** and **replay-checked**) in review. All under the threat model of `docs/soundness.md` §1.1 (arbitrary Lean source, mistaken lakefile settings and stale build state; not hand-written `.lake` files or subverting lakefile code, for which the backstop is a clean build plus the image check and `lake run asm_extern_replay --image`). Remaining for milestone 1: `USize` (PR 1g); `USize` signatures are still rejected as unsupported. Open beyond milestone 1 (§15): verifying the per-row ISA citation table against the Intel SDM and AMD APM (milestone 2's audit) |
| 2 | Adversarial ABI tests | not started |
| 3 | `asm_vcgen` | not started |
| 4 | Example 2, release 0.1 | not started |
| 5 | Float ABI | not started |
| 6 | Float reals (Mathlib) | not started |
| 7 | Example 3 | not started |
| 8 | Lean objects | not started |
| 9 | Ergonomics | not started |
| 10 | Release 1.0 | not started |
