#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# The C side of the milestone-5c signatures (`docs/soundness.md` §10), after `lake build`: check
# that the prototypes `sigs.c` declares are exactly those in the generated C of
# `AsmExternalTests.Signatures`, then link `sigs.c` with the module's object-checked aggregate and
# run it.
set -euo pipefail
cd "$(dirname "$0")/../.."
agg=.lake/build/asm_extern/AsmExternalTests.Signatures/asm_extern.o
gen=.lake/build/ir/AsmExternalTests/Signatures.c
for f in "$agg" "$gen"; do
  [ -f "$f" ] || { echo "signatures: $f is missing; run lake build first" >&2; exit 1; }
done
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
grep -E '^[a-z0-9_]+ asm_extern_AsmExternalTests_Signatures_[A-Za-z0-9_]+\(.*\);$' "$gen" \
  | sort > "$out/generated"
grep -E '^[a-z0-9_]+ asm_extern_AsmExternalTests_Signatures_[A-Za-z0-9_]+\(.*\);$' \
  tests/signatures/sigs.c | sort > "$out/declared"
if ! diff -u "$out/generated" "$out/declared"; then
  echo "signatures: the prototypes in sigs.c differ from the generated C" >&2
  exit 1
fi
echo "signatures: $(wc -l < "$out/declared") prototypes agree with the generated C"
cc -std=c11 -O2 -Wall -Werror -o "$out/sigs" tests/signatures/sigs.c "$agg"
"$out/sigs"
