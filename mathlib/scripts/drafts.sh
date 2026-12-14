#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# The drafts in docs/example3-real/ of the example 3 setup files over the reals elaborate against
# this package, and fail exactly as the setup files in use do (tests/challenge/*.expected): with
# the same messages in the same order, line numbers aside; and their declarations (the lines
# starting with `def`, `theorem` or `@[`) are those of the setup files.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build AsmExternal AsmExternalMathlib > /dev/null
strip() { sed -E 's/^[^:]+:[0-9]+:[0-9]+: //'; }
failed=0
for pair in RSqrt/Fast:Fast Cbrt/Exact:Exact; do
  f="../docs/example3-real/${pair%%:*}.lean"
  expected="../tests/challenge/${pair##*:}.expected"
  if out="$(lake env lean -DwarningAsError=true "$f" 2>&1)"; then
    echo "error: $f builds, but it must fail" >&2
    failed=1
  elif ! diff -u <(strip < "$expected") <(printf '%s\n' "$out" | strip); then
    echo "error: $f fails with other messages than $expected" >&2
    failed=1
  elif ! diff -u <(grep -E '^(def|theorem|@\[)' "../Challenge/${pair%%:*}.lean") \
      <(grep -E '^(def|theorem|@\[)' "$f"); then
    echo "error: the declarations of $f differ from those of Challenge/${pair%%:*}.lean" >&2
    failed=1
  else
    echo "$f: fails with the messages of $expected, with the same declarations"
  fi
done
exit "$failed"
