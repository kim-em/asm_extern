# asm_extern: verified assembly behind Lean's `@[extern]`

Lean's `@[extern "sym"]` replaces a definition's compiled code with a call to a foreign symbol,
and Lean does not check that the two agree. With `asm_extern`, you write the function in x86-64
assembly and prove with [Kraken](https://github.com/AeneasVerif/kraken) that the assembly computes
the Lean definition; compiled code then calls the assembly.

The documentation is the manual, at <https://kim-em.github.io/asm_extern/>. Its source is in
[`manual/`](manual).
To use `asm_extern` in your own package, start with the
[Quick start](https://kim-em.github.io/asm_extern/quick-start/).

## Building

```
lake build   # the library, the tests and the examples
lake test    # run the linked assembly and check the results
```

## Lean toolchain

Pinned in `lean-toolchain`, currently `leanprover/lean4:v4.38.0-rc1`, tracking Lean release candidates
and stable releases; the Mathlib sub-projects move with it to Mathlib's tag for the same toolchain.
Each dependency bump is its own PR ([DEPENDENCIES.md](DEPENDENCIES.md)). The bumps are kept
current by an AI agent, see [kim-em/toolchain-bumps](https://github.com/kim-em/toolchain-bumps).

## Licence

Apache 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
