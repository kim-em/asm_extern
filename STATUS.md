# Status

See [PLAN.md](PLAN.md) for the full description and acceptance criteria of each milestone.

| # | Milestone | Status |
|---|---|---|
| 0 | Bootstrap | in review |
| 1 | Soundness closure | design note merged ([docs/soundness.md](docs/soundness.md)); PR 1a (bounded, non-vacuous `Implements`) merged; PR 1c (access rule and first-return theorem, in the model: `AsmExternal.Access`) merged; its per-row ISA citation table is unverified, and checking it against the Intel SDM and AMD APM is open (milestone 2's audit, `docs/soundness.md` §15); PR 1d (emitter `AsmExternal.Emit` and a standalone object checker `AsmExternal.ObjCheck`, tested on unit inputs; not yet wired into `@[asm_extern]`, which is 1e) merged; PR 1b (freeze, subset, certificate, logical replay) merged; PR 1e (reader, correspondence, signature and configuration checks, object and aggregate checks run on every build: **object-checked**, under the threat model of `docs/soundness.md` §1.1 (arbitrary Lean source, mistaken lakefile settings and stale build state; not hand-written `.lake` files or subverting lakefile code, for which the backstop is a clean build plus `lake run asm_extern_replay`) and with §12's override hygiene check still pending) in review; 1f (image check) not started |
| 2 | Adversarial ABI tests | not started |
| 3 | `asm_vcgen` | not started |
| 4 | Example 2, release 0.1 | not started |
| 5 | Float ABI | not started |
| 6 | Float reals (Mathlib) | not started |
| 7 | Example 3 | not started |
| 8 | Lean objects | not started |
| 9 | Ergonomics | not started |
| 10 | Release 1.0 | not started |
