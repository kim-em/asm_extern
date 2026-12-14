#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# Time a routine of example 3 with the benchmark of Challenge/bench/bench.c:
#
#   Challenge/bench/run.sh cbrt|rsqrt [--dist finite|positive] [--cpu N] [--ghz F] [--dump FILE]
#
# It builds the routine's module with its object-checked aggregate (`lake build
# Challenge.Cbrt.Exact:asm_extern.o`, or `Challenge.RSqrt.Fast`, in the package of example 3,
# `Challenge/`), compiles the benchmark with `cc -O2 -std=c11`, links it with the aggregate, and
# runs it with the given options, in the current directory (so a relative `--dump FILE` is relative
# to it). The default distribution is `finite` for `cbrt` and `positive` for `rsqrt`.
set -euo pipefail
pkg="$(cd "$(dirname "$0")/.." && pwd)"
case "${1:-}" in
  cbrt) module=Challenge.Cbrt.Exact; dist=finite ;;
  rsqrt) module=Challenge.RSqrt.Fast; dist=positive ;;
  *) echo "usage: Challenge/bench/run.sh cbrt|rsqrt [OPTION]..." >&2; exit 2 ;;
esac
routine="$1"
shift
(cd "$pkg" && lake build "$module:asm_extern.o" > /dev/null)
agg="$pkg/.lake/build/asm_extern/$module/asm_extern.o"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
cc -O2 -std=c11 -Wall -Werror -DROUTINE="asm_extern_$routine" -o "$out/bench" \
  "$pkg/bench/bench.c" "$agg"
"$out/bench" --dist "$dist" "$@"
