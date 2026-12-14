#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Build and run the raw-NaN harness (`docs/floats.md` §9) against the object-checked aggregate of
# `AsmExternalTests.Float`, after `lake build`.
set -euo pipefail
cd "$(dirname "$0")/../.."
agg=.lake/build/asm_extern/AsmExternalTests.Float/asm_extern.o
[ -f "$agg" ] || { echo "rawnan: $agg is missing; run lake build first" >&2; exit 1; }
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cc -std=c11 -O2 -Wall -Werror -o "$out/rawnan" tests/floats/rawnan.c "$agg"
"$out/rawnan"
