#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Build and run the raw-NaN harness (`docs/floats.md` §9) against the object-checked aggregate of
# `AsmExternalTests.Float` and `AsmExternalTests.Float64`, after `lake build`.
set -euo pipefail
cd "$(dirname "$0")/../.."
agg=.lake/build/asm_extern/AsmExternalTests.Float/asm_extern.o
agg64=.lake/build/asm_extern/AsmExternalTests.Float64/asm_extern.o
for f in "$agg" "$agg64"; do
  [ -f "$f" ] || { echo "rawnan: $f is missing; run lake build first" >&2; exit 1; }
done
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cc -std=c11 -O2 -Wall -Werror -o "$out/rawnan" tests/floats/rawnan.c "$agg" "$agg64"
"$out/rawnan"
