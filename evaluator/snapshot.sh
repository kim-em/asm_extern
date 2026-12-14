#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# Produce the agent's snapshot of example 3 (evaluator/PROTOCOL.md):
#
#   evaluator/snapshot.sh REV OUT [--with-packages]
#
# OUT (which must not exist) becomes a fresh git repository with a single commit, tagged
# `challenge`: the tree of the commit REV minus the paths in EXCLUDE below, so no history is
# included. With `--with-packages`, the dependency checkouts of .lake/packages are copied too (each
# must be at the revision REV's lake-manifest.json pins, with no tracked file changed), since the
# agent's container has no network access. The exclusion list is published with the results.
set -euo pipefail

EXCLUDE=(
  PLAN.md
  STATUS.md
  docs
  evaluator
  # The manual chapter of example 3, and its placeholder files, which will hold the solutions.
  manual/Manual/Agent.lean
  manual/placeholders
  # Directories that will hold solutions, transcripts and results (none exist yet).
  evaluator/results
  solutions
  transcripts
)

if [ $# -lt 2 ]; then
  echo "usage: evaluator/snapshot.sh REV OUT [--with-packages]" >&2
  exit 2
fi
rev="$1" out="$2" packages="${3:-}"
repo="$(cd "$(dirname "$0")/.." && pwd)"
[ -e "$out" ] && { echo "snapshot: $out exists" >&2; exit 1; }
commit="$(git -C "$repo" rev-parse --verify "$rev^{commit}")"

mkdir -p "$out"
git -C "$repo" archive "$commit" | tar -x -C "$out"
for p in "${EXCLUDE[@]}"; do
  rm -rf "${out:?}/$p"
done
for p in "${EXCLUDE[@]}"; do
  [ ! -e "$out/$p" ] || { echo "snapshot: $p is still present" >&2; exit 1; }
done

author="$(git -C "$repo" log -1 --format='%an' "$commit")"
email="$(git -C "$repo" log -1 --format='%ae' "$commit")"
git -C "$out" init -q
git -C "$out" add -A
GIT_AUTHOR_DATE="$(git -C "$repo" log -1 --format='%aI' "$commit")" \
GIT_COMMITTER_DATE="$(git -C "$repo" log -1 --format='%aI' "$commit")" \
  git -C "$out" -c user.name="$author" -c user.email="$email" commit -q -m "Example 3"
git -C "$out" tag challenge

if [ "$packages" = "--with-packages" ]; then
  mkdir -p "$out/.lake/packages"
  python3 -I - "$out/lake-manifest.json" <<'PY' | while read -r name want; do
import json, sys
for p in json.load(open(sys.argv[1]))["packages"]:
    print(p["name"], p["rev"])
PY
    src="$repo/.lake/packages/$name"
    have="$(git -C "$src" rev-parse HEAD)"
    [ "$have" = "$want" ] || { echo "snapshot: $name is at $have, not $want" >&2; exit 1; }
    [ -z "$(git -C "$src" status --porcelain --untracked-files=no)" ] \
      || { echo "snapshot: $name has changed files" >&2; exit 1; }
    cp -a "$src" "$out/.lake/packages/"
  done
fi

echo "snapshot: $out, from $commit, without: ${EXCLUDE[*]}"
