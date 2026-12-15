#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Memory regressions for the closers of `asm_vcgen`'s goals, after `lake build`: each file must
# elaborate (with the kernel's checks) within the budget, in kilobytes.
set -euo pipefail
cd "$(dirname "$0")/../.."
budget=${MEMORY_BUDGET_KB:-3000000}
for f in tests/memory/*.lean; do
  out=$(mktemp)
  if ! /usr/bin/time -f '%M' -o "$out" lake env lean "$f"; then
    echo "memory: $f does not elaborate" >&2; rm -f "$out"; exit 1
  fi
  kb=$(tail -1 "$out"); rm -f "$out"
  if [ "$kb" -gt "$budget" ]; then
    echo "memory: $f took $kb KB, above the budget of $budget KB" >&2; exit 1
  fi
  echo "memory: $f within budget ($kb KB)"
done
