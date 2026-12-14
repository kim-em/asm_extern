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
# included. With `--with-packages`, the dependency checkouts are copied too, with their builds:
# those of `.lake/packages` (the root package) and of `mathlib/.lake/packages` (Mathlib with its
# cache, for `mathlib/` and the package of example 3, `Challenge/`). Each must be at the revision
# that REV's manifests pin, with no tracked file changed. The agent's container has no network
# access. The exclusion list is published with the results.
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

# Copy the dependency checkouts that the manifest `$1` (of the snapshot) pins from the directory
# `$2` of this repository to the same directory of the snapshot. Each must be at the pinned revision,
# with no tracked file changed; its build outputs (`.lake/`) come along, so for Mathlib its cache.
# A manifest that the commit does not have (as before `mathlib/` and `Challenge/` existed) is
# skipped.
copy_packages() {
  local manifest="$1" dir="$2"
  [ -f "$out/$manifest" ] || return 0
  mkdir -p "$out/$dir"
  python3 -I - "$out/$manifest" <<'PY' | while read -r name want; do
import json, sys
for p in json.load(open(sys.argv[1]))["packages"]:
    if p["type"] == "git":
        print(p["name"], p["rev"])
PY
    src="$repo/$dir/$name"
    have="$(git -C "$src" rev-parse HEAD)"
    [ "$have" = "$want" ] || { echo "snapshot: $dir/$name is at $have, not $want" >&2; exit 1; }
    [ -z "$(git -C "$src" status --porcelain --untracked-files=no)" ] \
      || { echo "snapshot: $dir/$name has changed files" >&2; exit 1; }
    # A reflink copy where the file system supports it: Mathlib's build is several GB.
    [ -e "$out/$dir/$name" ] || cp -a --reflink=auto "$src" "$out/$dir/"
  done
}

if [ "$packages" = "--with-packages" ]; then
  # The root package's dependencies.
  copy_packages lake-manifest.json .lake/packages
  # Those of `mathlib/` and of the package of example 3 (`Challenge/`), which share
  # `mathlib/.lake/packages`: Mathlib, with its build, and the rest.
  copy_packages mathlib/lake-manifest.json mathlib/.lake/packages
  copy_packages Challenge/lake-manifest.json mathlib/.lake/packages
fi

echo "snapshot: $out, from $commit, without: ${EXCLUDE[*]}"
