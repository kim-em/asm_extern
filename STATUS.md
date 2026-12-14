# Status

See [PLAN.md](PLAN.md) for the full description and acceptance criteria of each milestone.

| # | Milestone | Status |
|---|---|---|
| 0 | Bootstrap | in review |
| 1 | Soundness closure | complete. Design note [docs/soundness.md](docs/soundness.md); PRs 1a (bounded, non-vacuous `Implements`), 1b (freeze, subset, certificate, logical replay), 1c (access rule and first-return theorem, in the model), 1d (emitter and object checker), 1e (reader, correspondence, signature and configuration checks: **object-checked**) 1f (image check with the checked link, binding, the SHSTK note, replay bound to the image, override hygiene: **image-checked** and **replay-checked**) and 1g (`USize` arguments and results, with the `size_t` probe and the `numBits` checks) merged. All under the threat model of `docs/soundness.md` §1.1 (arbitrary Lean source, mistaken lakefile settings and stale build state; not hand-written `.lake` files or subverting lakefile code, for which the backstop is a clean build plus the image check and `lake run asm_extern_replay --image`). The per-row ISA citation table was verified against the Intel SDM and AMD APM in PR 2c (milestone 2) |
| 2 | Adversarial ABI tests | in progress. PR 2a: the audit script (`scripts/audit.sh`, with `asm_extern_audit` and negative fixtures in `tests/audit/`; it covers the library, the tests, `examples/` and the downstream fixture), the weekly dependency-tracking job (`.github/workflows/tracking.yml`, `scripts/tracking.py`, dry run on every PR) and the lean.h static assertions (`tests/abi/`) |
| 3 | `asm_vcgen` | in review: `AsmExternal/VCGen.lean`, for leaf routines without memory access (branches split, loops rejected); `double`, `umax`, `isZero`, `inc`, the `USize` routines, the downstream fixture and SipHash proved with it |
| 4 | Example 2, release 0.1 | example 2 (SipHash-1-3, [`examples/SipHash`](examples/SipHash/README.md)) in review; release 0.1 not started |
| 5 | Float ABI | in progress: Kraken pinned to `combined/asm-external` (#359, #360, #361 and the SSE scalar branch), with hardwarefloat through it; design note [docs/floats.md](docs/floats.md) (5a); the `float-v1` profile for `Float32` (5b: statement, subset, access rule and first return, certificate, non-vacuity, emitter, object, reader, image and replay checks; `fabs`, `fmin` and `fminOne` proved and image-checked, raw-NaN C harness) in review |
| 6 | Float reals (Mathlib) | not started |
| 7 | Example 3 | in progress: the contract definitions, in exact rational form ([`Challenge/`](Challenge/README.md)), merged. In review: `Frugal` over the `float-v1` instructions; the setup files `Challenge/RSqrt/Fast.lean` and `Challenge/Cbrt/Exact.lean` (their expected failures checked by `tests/challenge/setup.sh`); the completed fixture against relaxed contracts (`tests/challenge/`); the checker `lake exe check`; the benchmark harness `Challenge/bench/`; and `evaluator/` (the benchmark protocol, the `cr_cbrtf` baseline, the exact oracle and `snapshot.sh`). The target placeholders in `Challenge/Cbrt/Exact.lean` are filled in from the baseline measured on the reference machine |
| 8 | Lean objects | not started |
| 9 | Ergonomics | not started |
| 10 | Release 1.0 | not started |
