#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Mutants of the in-place routine `zeroFirst` (`tests/AsmExternTests/InPlace.lean`) in the checked
# copy of the test executable `asm_extern_demo`, each killed by the runtime checks of
# `inPlaceChecks` (`tests/AsmExternTests/Main.lean`). The routine starts with the guard
# `cmpl $1, (%rdi)` (`83 3f 01`) and `jne` to the stub (`75 rel8`); each mutant patches one byte of
# the image, which the image check would reject, and the patched copy must fail the named check.
# Run from the repository root after `lake run asm_extern_imagecheck asm_extern_demo`.
set -euo pipefail
cd "$(dirname "$0")/../.."
img=.lake/build/asm_extern/image/exe/asm_extern/asm_extern_demo/elf/asm_extern_demo
sym=asm_extern_AsmExternTests_InPlace_zeroFirst
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
fail=0
# The unpatched copy passes every check of the routine.
"$img" > "$t/out" 2>&1 || true
if grep -q '^FAIL: zeroFirst' "$t/out" || ! grep -qF 'ok: zeroFirst multi-threaded: value' "$t/out"; then
  echo "FAIL: the checked image does not pass the checks of zeroFirst"; fail=1
fi
# No core files from the mutants that crash.
ulimit -c 0
# `mutant NAME CHECK OFF:HEX...`: the image with the byte at the routine + OFF set to HEX, for
# each OFF:HEX, must fail the check CHECK, or with CHECK = SIGSEGV, die of a segmentation fault.
mutant() {
  local name=$1 want=$2 rc=0
  shift 2
  cp "$img" "$t/$name"
  for p in "$@"; do python3 -I tests/image-fixture/elfpatch.py byte "$t/$name" "$t/$name" "$sym:$p"; done
  chmod +x "$t/$name"
  "$t/$name" > "$t/out" 2>&1 || rc=$?
  if { [ "$want" = SIGSEGV ] && [ "$rc" = 139 ]; } ||
     { [ "$rc" != 0 ] && grep -qF "FAIL: $want " "$t/out"; }; then echo "ok: $name (fails \`$want\`)"
  else echo "FAIL: $name survives (exit $rc, expected \`$want\`)"; fail=1; fi
}
# The guard's `jne` made `jmp`: the fallback is always taken, so the exclusive array is copied.
mutant always-fallback "zeroFirst exclusive: in place" 3:eb
# The guard compares with 2: the exclusive array is copied.
mutant cmp2 "zeroFirst exclusive: in place" 2:02
# The `jne` made `jl` (count below 1): a shared array (count 2) is updated in place.
mutant jl "zeroFirst shared: original unchanged" 3:7c
# The `jne` made `jg` (count above 1): a persistent array (count 0) is updated in place. The
# array, a closed term, is static data in a read-only segment, so the store faults.
mutant jg SIGSEGV 3:7f
# The guard made `cmpl $0` and `jge` (count 0 or more): only a multi-threaded array (a negative
# count) is updated in place; the exclusive one is copied, which the multi-threaded checks do not
# see.
mutant mt "zeroFirst multi-threaded: original unchanged" 2:00 3:7d
exit $fail
