#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# Measure the baseline of example 3, CORE-MATH's correctly rounded `cr_cbrtf` (MIT licensed), under
# the protocol of evaluator/PROTOCOL.md:
#
#   evaluator/baseline.sh [--cpu N] [--ghz F]
#
# It fetches CORE-MATH at the pinned revision from its public repository, compiles
# src/binary32/cbrt/cbrtf.c on its own with the pinned flags, links it with the snapshot's
# benchmark (Challenge/bench/bench.c, `ROUTINE=cr_cbrtf`), validates the outputs on the benchmark's
# inputs against the exact oracle (evaluator/Oracle.lean), and runs the benchmark on the primary
# distribution `finite` five times. The medians of the five medians fill in TARGET_THROUGHPUT_NS,
# TARGET_LATENCY_NS, TARGET_THROUGHPUT_CYCLES and TARGET_LATENCY_CYCLES (with `--ghz`) in
# Challenge/Cbrt/Exact.lean.
set -euo pipefail
cd "$(dirname "$0")/.."

CORE_MATH_URL=https://gitlab.inria.fr/core-math/core-math.git
CORE_MATH_REV=e47f6991d5504025b5f533109c4bf0d82a02e905
CC="${CC:-gcc}"
CFLAGS=(-O3 -march=x86-64 -std=gnu11)
BENCH_CFLAGS=(-O2 -std=c11 -Wall -Werror)

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
git -c advice.detachedHead=false clone -q --filter=blob:none --no-checkout "$CORE_MATH_URL" \
  "$work/core-math"
git -C "$work/core-math" checkout -q "$CORE_MATH_REV" -- src/binary32/cbrt/cbrtf.c LICENSE
echo "baseline: CORE-MATH $CORE_MATH_REV, src/binary32/cbrt/cbrtf.c"
echo "baseline: $("$CC" --version | head -n 1), flags ${CFLAGS[*]}"
"$CC" "${CFLAGS[@]}" -c -o "$work/cbrtf.o" "$work/core-math/src/binary32/cbrt/cbrtf.c"
"$CC" "${BENCH_CFLAGS[@]}" -DROUTINE=cr_cbrtf -o "$work/bench" Challenge/bench/bench.c \
  "$work/cbrtf.o"

lake build Challenge > /dev/null
for dist in finite positive; do
  "$work/bench" --dist "$dist" --dump "$work/$dist.dump" "$@" > /dev/null
  lake env lean --run evaluator/Oracle.lean cbrt "$work/$dist.dump"
done
# Five runs; the result is the median of their medians.
for i in 1 2 3 4 5; do
  "$work/bench" --dist finite "$@" | tee "$work/run$i.txt"
done
for what in throughput latency; do
  ns="$(grep -h "^$what" "$work"/run*.txt | awk '{print $3}' | sort -g | sed -n 3p)"
  cycles="$(grep -h "^$what" "$work"/run*.txt | sed -n 's/.*, \([0-9.]*\) cycles$/\1/p' | sort -g \
    | sed -n 3p)"
  echo "baseline: $what, median of 5 medians: $ns ns/call${cycles:+, $cycles cycles}"
done
