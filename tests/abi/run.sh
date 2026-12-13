#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# The ABI static assertions (PLAN.md, "ABI tests"): lean_abi.c compiled with the toolchain's C
# compiler (`leanc`, the toolchain's clang with the toolchain's include directory, as Lake
# compiles Lean's C) against the toolchain's lean.h. Then the fixture: for every assertion N,
# the file compiled with `-DABI_NEGATE=N` (assertion N negated) must fail, with N's message.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
prefix="$(cd "$here/../.." && lean --print-prefix)"
cc="$prefix/bin/leanc"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

echo "C compiler: $cc"
"$cc" --version | head -n 1
echo "lean.h: $prefix/include/lean/lean.h"
compile() { "$cc" -std=c11 -Werror -c "$here/lean_abi.c" -o "$work/lean_abi.o" "$@"; }

compile
echo "ok: every assertion holds"

count="$(sed -n 's/^#define ABI_ASSERTIONS \([0-9]*\)$/\1/p' "$here/lean_abi.c")"
numbered="$(grep -cE '^ABI_ASSERT\([0-9]+,' "$here/lean_abi.c")"
if [ -z "$count" ] || [ "$numbered" -ne "$count" ]; then
  echo "::error::lean_abi.c: ABI_ASSERTIONS ($count) does not match its $numbered assertions"
  exit 1
fi
for n in $(seq 1 "$count"); do
  if compile "-DABI_NEGATE=$n" > "$work/neg.log" 2>&1; then
    echo "::error::lean_abi.c: negating assertion $n did not fail the build"
    exit 1
  fi
  if ! grep -qF "abi $n: " "$work/neg.log"; then
    cat "$work/neg.log"
    echo "::error::lean_abi.c: negating assertion $n failed without its message"
    exit 1
  fi
done
echo "ok: negating each of the $count assertions fails with its message"
if compile "-DABI_NEGATE=$((count + 1))" > "$work/neg.log" 2>&1 \
    || ! grep -qF "ABI_NEGATE names no assertion" "$work/neg.log"; then
  echo "::error::lean_abi.c: an ABI_NEGATE beyond the last assertion was not rejected"
  exit 1
fi
echo "ok: ABI_NEGATE beyond the last assertion is rejected"
