#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# The replay's pinned Kraken (docs/soundness.md §5.5) must be at the revision `asm_external`'s
# manifest pins, with no change to a tracked file. A local clone of Kraken is required ahead of
# `asm_external`, at another revision (a commit on top of the pinned one), and then at the pinned one with a tracked file changed.
# Both are rejected before anything is built.
set -u
cd "$(dirname "$0")"
src=../../.lake/packages/Kraken
pinned=$(git -C "$src" rev-parse HEAD)
log=$(mktemp)
trap 'rm -rf kraken .lake lake-manifest.json "$log"' EXIT
fail=0
# `case NAME MESSAGE`: the replay must fail with MESSAGE, and build nothing.
case_() {
  rm -rf .lake lake-manifest.json
  if lake run asm_extern_replay > "$log" 2>&1; then
    cat "$log"; echo "FAIL: $1: the replay ran"; fail=1
  elif ! grep -qF -- "$2" "$log"; then
    cat "$log"; echo "FAIL: $1: the replay fails, but without the message: $2"; fail=1
  elif [ -d .lake/build ]; then
    echo "FAIL: $1: the replay built something before rejecting Kraken"; fail=1
  else
    echo "ok: $1"
  fi
}
rm -rf kraken
git -c advice.detachedHead=false clone -q "$src" kraken
git -C kraken checkout -q --detach "$pinned"
# Another revision: a commit on top of the pinned one.
git -C kraken -c user.name=fixture -c user.email=fixture@invalid commit -q --allow-empty -m other
case_ wrong-revision "is at $(git -C kraken rev-parse HEAD), but \`asm_external\` pins $pinned"
git -C kraken checkout -q --detach "$pinned"
echo "-- changed" >> "kraken/$(git -C kraken ls-files '*.lean' | head -1)"
case_ dirty "has changes to tracked files"
exit $fail
