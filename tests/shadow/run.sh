#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# The replay loads the pinned modules from explicit locations (the parts that the base file of
# `lake run asm_extern_replay` names): a copy of a pinned module earlier in `LEAN_PATH` must be
# rejected, not used as the base. One case per pinned package whose modules a fixture can copy:
# `AsmExtern` (this package) and `LeanObjectModel` (the pinned `lean_object_model`). Run after
# `lake build` and `lake run asm_extern_replay`, which writes the base file and the inventory used
# here.
set -euo pipefail
cd "$(dirname "$0")/../.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
sysroot="$(lean --print-prefix)"
base="$PWD/.lake/build/asm_extern/replay/base.json"
inv="$PWD/.lake/build/asm_extern/lib/AsmExternTests/inventory.json"
for f in "$base" "$inv"; do
  [ -f "$f" ] || { echo "shadow: $f is missing; run lake run asm_extern_replay first" >&2; exit 1; }
done

# case_ NAME DIR MODULE: the build directory DIR of a package holds MODULE; a copy of its
# `.olean` parts (and of its submodules) first in `LEAN_PATH` must be rejected.
case_() {
  local name=$1 dir=$2 mod=$3 shadow="$out/$1"
  mkdir -p "$shadow"
  cp -r "$dir/$mod" "$dir/$mod".olean* "$shadow"
  if lake env sh -c "LEAN_PATH=$shadow:\$LEAN_PATH .lake/build/bin/asm_extern_replay \
      --sysroot $sysroot --base $base --inventory $inv AsmExternTests.Inc" \
      > "$out/$name.log" 2>&1; then
    cat "$out/$name.log"
    echo "shadow: replay accepted a shadowed copy of the pinned module $mod" >&2
    exit 1
  fi
  # Without `-q`, so that the first `grep` is not cut off by a closed pipe (`pipefail`).
  if ! grep -F "imports \`$mod" "$out/$name.log" | grep -F "but the pinned module is" \
      > /dev/null; then
    cat "$out/$name.log"
    echo "shadow: the replay of a shadowed $mod failed, but not on the shadowed module" >&2
    exit 1
  fi
  grep -m1 -F "but the pinned module is" "$out/$name.log"
  echo "ok: a shadowed copy of $mod is rejected"
}

case_ asmextern .lake/build/lib/lean AsmExtern
case_ lean-object-model .lake/packages/lean_object_model/.lake/build/lib/lean LeanObjectModel
