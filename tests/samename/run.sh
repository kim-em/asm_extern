#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# A root package named `asm_external` (docs/soundness.md §11). Lake loads both packages only when
# it resolves the dependencies afresh, so the manifest is removed first. The facets must reject
# the workspace, and never run this package's same-named executables.
set -u
cd "$(dirname "$0")"
rm -rf .lake lake-manifest.json
log=$(mktemp)
trap 'rm -f lake-manifest.json "$log"' EXIT
msg='asm_extern: the workspace has another package named `asm_external`'
if lake build "+SameName.Xor:asm_extern.o" > "$log" 2>&1; then
  cat "$log"; echo "FAIL: a root package named asm_external builds"; exit 1
fi
if ! grep -qF -- "$msg" "$log"; then
  cat "$log"; echo "FAIL: the build fails, but without the message: $msg"; exit 1
fi
for exe in asm_extern_read asm_extern_objcheck; do
  if [ -e ".lake/build/bin/$exe" ]; then
    echo "FAIL: the root package's $exe was built (used as a checker)"; exit 1
  fi
done
echo "ok: a root package named asm_external is rejected: $msg"
