#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# The setup files of example 3 do not build as distributed: every unfinished proof is reported, and
# `@[asm_extern]` rejects a spec that is not proved. Each must fail with exactly the messages in
# tests/challenge/<name>.expected, elaborated as `lake build` does (with `warningAsError`), in the
# package of example 3 (`Challenge/`).
set -euo pipefail
cd "$(dirname "$0")/../.."
# The imports of the setup files.
(cd Challenge && lake build AsmExtern MathlibFloat Mathlib.Analysis.Real.Sqrt \
  Mathlib.Analysis.SpecialFunctions.Pow.Real > /dev/null)
failed=0
for f in Challenge/RSqrt/Fast.lean Challenge/Cbrt/Exact.lean; do
  expected="tests/challenge/$(basename "$f" .lean).expected"
  if out="$(cd Challenge && lake env lean -DwarningAsError=true "../$f" 2>&1 | sed 's|^\.\./||')"; then
    echo "error: $f builds, but it must fail" >&2
    failed=1
  elif ! diff -u "$expected" <(printf '%s\n' "$out"); then
    echo "error: $f fails with other messages than $expected" >&2
    failed=1
  else
    echo "$f: fails with exactly the expected messages"
  fi
done
exit "$failed"
