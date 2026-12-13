#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# The negative fixtures of scripts/audit.sh: each is added to a temporary copy of the tracked
# files, and the audit of that copy (`--root`) must fail with the fixture's message. The Lean
# fixtures are compiled first, into this repository's build directory (Lean finds a module's
# `.olean` in the search-path entry of its root namespace, so it cannot live elsewhere), and
# removed afterwards. One fixture must pass. Needs a built tree (`lake build` here and in
# tests/downstream).
set -euo pipefail

repo="$(cd "$(dirname "$0")/../.." && pwd)"
here="$repo/tests/audit"
work="$(mktemp -d)"
lib="$repo/.lake/build/lib/lean"
fixture_oleans=("$lib/AsmExternal/AuditFixture.olean" "$lib/AsmExternalTests/AuditFixture.olean")
cleanup() { rm -rf "$work"; rm -f "${fixture_oleans[@]}"; }
trap cleanup EXIT
n=0

# A copy of the tracked files, in `$work/$1`.
copy_tree() {
  mkdir -p "$work/$1"
  (cd "$repo" && git ls-files -z | tar --null -T - -cf -) | tar -xf - -C "$work/$1"
}

# run_case NAME FIXTURE DEST SRCROOT ONLY EXPECT
#   copy, add FIXTURE at DEST; for ONLY=lean compile it with the module root SRCROOT; run the
#   audit; EXPECT is `pass`, or a message the failing audit must print.
run_case() {
  local name="$1" fixture="$2" dest="$3" srcroot="$4" only="$5" expect="$6"
  n=$((n + 1))
  local t="$work/$name"
  copy_tree "$name"
  if [ -n "$fixture" ]; then
    mkdir -p "$(dirname "$t/$dest")"
    sed "s/NATIVE_TACTIC/native""_decide/" "$here/$fixture" > "$t/$dest"
  fi
  if [ "$only" = lean ]; then
    local rel="${dest#"$srcroot"/}"
    (cd "$repo" && lake env lean -R "$t/$srcroot" -o "$lib/${rel%.lean}.olean" "$t/$dest")
  fi
  local status=0
  "$repo/scripts/audit.sh" --root "$t" --only "$only" > "$work/$name.log" 2>&1 || status=$?
  rm -f "${fixture_oleans[@]}"
  if [ "$expect" = pass ]; then
    if [ "$status" -ne 0 ]; then
      cat "$work/$name.log"
      echo "::error::audit fixture $name: the audit rejected a clean tree"
      exit 1
    fi
  else
    if [ "$status" -eq 0 ]; then
      cat "$work/$name.log"
      echo "::error::audit fixture $name: the audit accepted it"
      exit 1
    fi
    if ! grep -qF -- "$expect" "$work/$name.log"; then
      cat "$work/$name.log"
      echo "::error::audit fixture $name: rejected, but without the message: $expect"
      exit 1
    fi
  fi
  echo "ok: $name ($( [ "$expect" = pass ] && echo passes || echo "rejected: $expect"))"
}

# Source checks.
run_case clean Clean.lean AsmExternal/AuditFixture.lean . sources pass
run_case sorry Sorry.lean AsmExternal/AuditFixture.lean . sources \
  "AsmExternal/AuditFixture.lean:8: \`sorry\` outside the allowed files (sorry check)"
run_case native Native.lean tests/AsmExternalTests/AuditFixture.lean tests sources \
  "tests/AsmExternalTests/AuditFixture.lean:9: \`native_""decide\` is not allowed anywhere (native check)"
run_case extern-source Extern.lean AsmExternal/AuditFixture.lean . sources \
  "AsmExternal/AuditFixture.lean:10: \`extern\` in the library (override check)"
run_case implemented-by-source ImplementedBy.lean AsmExternal/AuditFixture.lean . sources \
  "AsmExternal/AuditFixture.lean:12: \`implemented_by\` in the library (override check)"

# A stale allow list: the rejection fixture no longer contains `sorry`.
n=$((n + 1))
copy_tree stale
sed -i 's/:= sorry$/:= proof_elided/' "$work/stale/tests/AsmExternalTests/Errors.lean"
if "$repo/scripts/audit.sh" --root "$work/stale" --only sources > "$work/stale.log" 2>&1 \
    || ! grep -qF "tests/AsmExternalTests/Errors.lean: allowed to contain \`sorry\` but has none" \
      "$work/stale.log"; then
  cat "$work/stale.log"
  echo "::error::audit fixture stale: a stale sorry allow list was not rejected"
  exit 1
fi
echo "ok: stale (rejected: an allowed file without sorry)"

# Lean checks.
run_case extern Extern.lean AsmExternal/AuditFixture.lean . lean \
  "the library declaration \`AsmExternal.AuditFixture.fixtureAdd\` (module \`AsmExternal.AuditFixture\`) has \`@[extern]\`"
run_case implemented-by ImplementedBy.lean AsmExternal/AuditFixture.lean . lean \
  "the library declaration \`AsmExternal.AuditFixture.fixtureSucc\` (module \`AsmExternal.AuditFixture\`) has \`@[implemented_by AsmExternal.AuditFixture.fixtureOther]\`"
run_case certificate Certificate.lean tests/AsmExternalTests/AuditFixture.lean tests lean \
  "the certificate \`AsmExternalTests.AuditFixture.fixtureRoutine._asm_verified\` depends on the axiom(s) [AsmExternalTests.AuditFixture.fixtureCheat]"
run_case theorem Theorem.lean AsmExternal/AuditFixture.lean . lean \
  "the theorem \`AsmExternal.AuditFixture.fixtureLemma\` depends on the axiom(s) [AsmExternal.AuditFixture.fixtureCheat]"

echo "audit fixtures: $n case(s) passed"
