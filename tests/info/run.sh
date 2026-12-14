#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# The build level that `#asm_extern_info` reports (AsmExternal/Info.lean), on the test executable
# `asm_extern_demo`: run `lake run asm_extern_imagecheck asm_extern_demo` and
# `lake run asm_extern_replay --image asm_extern_demo` first, from the repository root. Then the
# routine `umax` is replay-checked in that image; with the image record removed (in a copy of the
# build directory's image records) it is object-checked; and with its emitted source edited, the
# report says the build directory is stale.
set -euo pipefail
cd "$(dirname "$0")/../.."
img=.lake/build/asm_extern/image/exe/asm_external/asm_extern_demo
src=.lake/build/asm_extern/AsmExternalTests.Max/asm_extern_AsmExternalTests_Max_umax.s
work=$(mktemp -d)
trap 'if [ -e "$work/image.json" ]; then mv "$work/image.json" "$img/image.json"; fi;
  if [ -e "$work/umax.s" ]; then mv "$work/umax.s" "$src"; fi; rm -rf "$work"' EXIT

level() { lake env lean tests/info/Level.lean 2>&1 | grep -F 'build level:' ; }
expect() {
  local got; got=$(level)
  if ! grep -qF "$1" <<<"$got"; then
    echo "info: expected '$1', got '$got'" >&2; exit 1
  fi
  echo "info: $1"
}

expect "build level: replay-checked"
lake env lean tests/info/Level.lean 2>&1 | grep -qF "image-checked: exe asm_external/asm_extern_demo"

mv "$img/image.json" "$work/image.json"
expect "build level: object-checked"
mv "$work/image.json" "$img/image.json"

cp -p "$src" "$work/umax.s"
echo "# edited" >> "$src"
expect "build level: stale"
mv "$work/umax.s" "$src"

expect "build level: replay-checked"
echo "info: passed"
