#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# Records the highlighting of the Lean files that the manual shows but cannot import, because they
# need Mathlib: each is elaborated in its own package by SubVerso's `subverso-extract-mod` (the
# manual's pinned SubVerso), which writes its tokens, hovers and messages to a JSON file here. The
# manual's `highlightedFile` block reads that file and checks that it records the file as it is
# now, byte for byte. CI runs this script and checks that the committed files are current.
#
# Needs the Mathlib cache (`lake exe cache get` in mathlib/) and the manual's dependencies.
set -euo pipefail

repo="$(cd "$(dirname "$0")/../.." && pwd)"
out="$repo/manual/highlighted"

(cd "$repo/manual" && lake build subverso-extract-mod > /dev/null)
extract="$repo/manual/.lake/packages/subverso/.lake/build/bin/subverso-extract-mod"

# The challenge's setup files. Their imports are built; the files themselves do not build by
# design (the attribute refuses an unproved spec), and the error is part of the record.
(cd "$repo/Challenge" && lake build AsmExtern MathlibFloat Mathlib.Analysis.Real.Sqrt \
  Mathlib.Analysis.SpecialFunctions.Pow.Real > /dev/null)
for mod in Challenge.RSqrt.Fast Challenge.Cbrt.Exact; do
  (cd "$repo/Challenge" && lake env "$extract" "$mod" "$out/$mod.json")
done
