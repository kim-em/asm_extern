# asm_extern: verified assembly behind Lean's `@[extern]`

Lean's `@[extern "sym"]` replaces a definition's compiled code with a call to a foreign symbol,
and Lean does not check that the two agree. With `asm_extern`, you write the function in x86-64
assembly and prove with [Kraken](https://github.com/AeneasVerif/kraken) that the assembly computes
the Lean definition; compiled code then calls the assembly.

The documentation is the manual, at <https://kim-em.github.io/asm_extern/>. Its source is in
[`manual/`](manual).

## Building

```
lake build   # the library and the tests
lake test    # run the linked assembly and check the results
```

## Licence

Apache 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
