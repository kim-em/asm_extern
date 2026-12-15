#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# Offline tests of scripts/tracking.py, against the fixture tree tree/ and the GitHub responses
# in github.json: which rows are tracked and skipped (the "not yet depended on" and "fork only"
# rows are never queried: github.json has no response for them), and which issue is opened,
# updated or reopened.
# Then the two disagreements between the table and the breadcrumbs must be rejected.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
script="$here/../../scripts/tracking.py"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

python3 -I "$script" --root "$here/tree" --fixture "$here/github.json" > "$work/out.txt"
if ! diff -u "$here/expected.txt" "$work/out.txt"; then
  echo "::error::tracking.py: unexpected plan for the fixture"
  exit 1
fi
echo "ok: plan"

# expect_error NAME MESSAGE: the tree in $work/NAME must be rejected with MESSAGE.
expect_error() {
  if python3 -I "$script" --root "$work/$1" --fixture "$here/github.json" > "$work/$1.log" 2>&1; then
    cat "$work/$1.log"
    echo "::error::tracking.py accepted the tree $1"
    exit 1
  fi
  if ! grep -qF -- "$2" "$work/$1.log"; then
    cat "$work/$1.log"
    echo "::error::tracking.py rejected the tree $1 without the message: $2"
    exit 1
  fi
  echo "ok: $1 (rejected: $2)"
}

# A row in use whose breadcrumb is gone.
cp -r "$here/tree" "$work/no-breadcrumb"
sed -i '/example\/gamma#3/d' "$work/no-breadcrumb/lakefile.lean"
expect_error no-breadcrumb "the row \`Gamma\` waits on example/gamma#3 but no \`TRACKING:\` breadcrumb names it"

# A breadcrumb whose row is not in use (a draft PR that something now pins).
cp -r "$here/tree" "$work/no-row"
echo "-- TRACKING: example/epsilon#5; switch to main once merged" >> "$work/no-row/lakefile.lean"
expect_error no-row "the breadcrumb \`TRACKING: example/epsilon#5\` (lakefile.lean:12) has no row in use"

# A fork-only row that names a PR.
cp -r "$here/tree" "$work/fork-only-pr"
sed -i 's/| no upstream PR yet | example `main` | fork only |/| example\/eta#7 | example `main` | fork only |/' "$work/fork-only-pr/DEPENDENCIES.md"
expect_error fork-only-pr "the row \`Eta\` is fork only but names the PR example/eta#7"

echo "tracking: all cases passed"
