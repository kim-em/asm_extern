#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# A root package named `Kraken` (docs/soundness.md §5.5). Lake resolves `asm_external`'s
# dependency `Kraken` to it when it resolves the dependencies afresh, so the manifest is removed
# first. The replay must refuse it as the pinned Kraken, before building anything.
set -u
cd "$(dirname "$0")"
rm -rf .lake lake-manifest.json
log=$(mktemp)
trap 'rm -rf .lake lake-manifest.json "$log"' EXIT
msg='the dependency `Kraken` of `asm_external` resolves to the root package'
if lake run asm_extern_replay > "$log" 2>&1; then
  cat "$log"; echo "FAIL: a replay with a root package named Kraken ran"; exit 1
fi
if ! grep -qF -- "$msg" "$log"; then
  cat "$log"; echo "FAIL: the replay fails, but without the message: $msg"; exit 1
fi
if [ -d .lake/build ]; then
  echo "FAIL: the replay built something before rejecting the workspace"; exit 1
fi
echo "ok: a root package named Kraken is not taken as the pinned Kraken"
