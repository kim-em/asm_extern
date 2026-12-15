#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# The setup files of the form of the contracts not in use (`docs/example3-real/` or
# `docs/example3-rational/`, kept for comparison; `Challenge.Check.form` names the form in use)
# still elaborate in the package of example 3, and fail exactly as the setup files in use do
# (tests/challenge/*.expected): with the same messages in the same order, line numbers aside. Their
# declarations to fill in (the lines starting with `def rsqrt`, `def cbrt`, `theorem` or `@[`) are
# those of the setup files; the contracts they state differ, being of the other form.
set -euo pipefail
cd "$(dirname "$0")/../.."
(cd Challenge && lake build AsmExtern Challenge > /dev/null)
strip() { sed -E 's/^[^:]+:[0-9]+:[0-9]+: //'; }
decls() { grep -E '^(def (rsqrt|cbrt)|theorem|@\[)' "$1"; }
failed=0
found=0
for dir in docs/example3-real docs/example3-rational; do
  [ -d "$dir" ] || continue
  for pair in RSqrt/Fast:Fast Cbrt/Exact:Exact; do
    found=1
    f="$dir/${pair%%:*}.lean"
    setup="Challenge/${pair%%:*}.lean"
    expected="tests/challenge/${pair##*:}.expected"
    if out="$(cd Challenge && lake env lean -DwarningAsError=true "../$f" 2>&1)"; then
      echo "error: $f builds, but it must fail" >&2
      failed=1
    elif ! diff -u <(strip < "$expected") <(printf '%s\n' "$out" | strip); then
      echo "error: $f fails with other messages than $expected" >&2
      failed=1
    elif ! diff -u <(decls "$setup") <(decls "$f"); then
      echo "error: the declarations of $f differ from those of $setup" >&2
      failed=1
    else
      echo "$f: fails with the messages of $expected, with the declarations of $setup"
    fi
  done
done
[ "$found" = 1 ] || { echo "error: no setup files of the other form in docs/" >&2; exit 1; }
exit "$failed"
