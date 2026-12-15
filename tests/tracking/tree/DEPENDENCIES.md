# Pinned dependencies (fixture of tests/tracking/run.sh)

| Dependency | Pinned to | Waiting on | Switch to | Status |
|---|---|---|---|---|
| Alpha | `example/alpha` `fix` @ `1111111` | [example/alpha#1](https://github.com/example/alpha/pull/1) | example `main` | in use (`lakefile.lean`) |
| Beta | `example/beta` `fix` @ `2222222` | example/beta#2 | example `main` | in use (`lakefile.lean`) |
| Gamma | `example/gamma` `fix` @ `3333333` | example/gamma#3 | example `main` | in use (`lakefile.lean`) |
| Delta | `example/delta` `fix` @ `4444444` | example/delta#4 | a tag | in use (`lakefile.lean`) |
| Epsilon | `example/epsilon` `draft` @ `5555555` | example/epsilon#5 (draft) | example `main` | not yet depended on |
| Zeta | a branch (to be pushed) | PR, to be opened | `main` | not yet required |
| Eta | `example/eta` `ours` @ `7777777`, a commit of ours | no upstream PR yet | example `main` | fork only |

A breadcrumb in prose is not one: `-- TRACKING: example/epsilon#5`.
