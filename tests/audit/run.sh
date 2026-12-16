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
fixture_oleans=("$lib/AsmExtern/AuditFixture.olean" "$lib/AsmExternTests/AuditFixture.olean")
cleanup() {
  kill $(jobs -p) 2> /dev/null || true
  wait 2> /dev/null || true
  rm -rf "$work"; rm -f "${fixture_oleans[@]}"
}
trap cleanup EXIT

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
  # Only its own: the other Lean fixture module may be in use by a case running at the same time.
  if [ "$only" = lean ]; then rm -f "$lib/${rel%.lean}.olean"; fi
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

# The cases run in parallel, in the background (`bg`), and `collect` prints their output in order.
# The source checks only read their own copy. A Lean check compiles its fixture into this
# repository's build directory, at the path of the fixture's module, and builds and runs the audit
# in this repository (`lean_cases`). So the cases of the same fixture module run one after the
# other; and the cases of the other module (`certificate`, `shared`) start only after the first
# Lean case has finished, when its audit has built the repository, so that the two audits' builds
# have nothing left to build.
jobs_started=()
bg() { # NAME FUNCTION
  while [ "$(jobs -rp | wc -l)" -ge "$(nproc)" ]; do wait -n || true; done
  jobs_started+=("$1")
  ( "$2"; echo 0 > "$work/$1.status" ) > "$work/$1.out" 2>&1 &
}
collect() {
  wait
  local j n=0 failed=0
  for j in "${jobs_started[@]}"; do
    cat "$work/$j.out"
    [ "$(cat "$work/$j.status" 2> /dev/null)" = 0 ] || failed=1
    n=$((n + $(grep -c '^ok: ' "$work/$j.out" || true)))
  done
  [ "$failed" = 0 ] || exit 1
  echo "audit fixtures: $n case(s) passed"
}

# Source checks.
src_clean() { run_case clean Clean.lean AsmExtern/AuditFixture.lean . sources pass; }
src_sorry() {
  run_case sorry Sorry.lean AsmExtern/AuditFixture.lean . sources \
    "AsmExtern/AuditFixture.lean:8: \`sorry\` outside the allowed files (sorry check)"
}
src_native() {
  run_case native Native.lean tests/AsmExternTests/AuditFixture.lean tests sources \
    "tests/AsmExternTests/AuditFixture.lean:9: \`native_""decide\` is not allowed anywhere (native check)"
}
src_extern() {
  run_case extern-source Extern.lean AsmExtern/AuditFixture.lean . sources \
    "AsmExtern/AuditFixture.lean:10: \`extern\` in the library (override check)"
}
src_implemented_by() {
  run_case implemented-by-source ImplementedBy.lean AsmExtern/AuditFixture.lean . sources \
    "AsmExtern/AuditFixture.lean:12: \`implemented_by\` in the library (override check)"
}

# A stale allow list: the rejection fixture no longer contains `sorry`.
src_stale() {
  copy_tree stale
  sed -i 's/:= sorry$/:= proof_elided/' "$work/stale/tests/AsmExternTests/Errors.lean"
  if "$repo/scripts/audit.sh" --root "$work/stale" --only sources > "$work/stale.log" 2>&1 \
      || ! grep -qF "tests/AsmExternTests/Errors.lean: allowed to contain \`sorry\` but has none" \
        "$work/stale.log"; then
    cat "$work/stale.log"
    echo "::error::audit fixture stale: a stale sorry allow list was not rejected"
    exit 1
  fi
  echo "ok: stale (rejected: an allowed file without sorry)"
}

# Lean checks.
lean_cases() {
  local cert
  run_case extern Extern.lean AsmExtern/AuditFixture.lean . lean \
    "the library declaration \`AsmExtern.AuditFixture.fixtureAdd\` (module \`AsmExtern.AuditFixture\`) has \`@[extern]\`"
  ( run_case certificate Certificate.lean tests/AsmExternTests/AuditFixture.lean tests lean \
      "the certificate \`AsmExternTests.AuditFixture.fixtureRoutine._asm_verified\` depends on the axiom(s) [AsmExternTests.AuditFixture.fixtureCheat]"
    # The audit memoizes each constant's axioms: the second certificate reaches the axiom only
    # through a constant that the first one's closure has already walked.
    run_case shared Shared.lean tests/AsmExternTests/AuditFixture.lean tests lean \
      "the certificate \`AsmExternTests.AuditFixture.fixtureSecond._asm_verified\` depends on the axiom(s) [AsmExternTests.AuditFixture.fixtureCheat]"
  ) > "$work/certificate.out" 2>&1 &
  cert=$!
  # If a case below fails (and exits), the certificate case is stopped first.
  trap 'kill "$cert" 2> /dev/null; wait "$cert" 2> /dev/null' EXIT
  run_case implemented-by ImplementedBy.lean AsmExtern/AuditFixture.lean . lean \
    "the library declaration \`AsmExtern.AuditFixture.fixtureSucc\` (module \`AsmExtern.AuditFixture\`) has \`@[implemented_by AsmExtern.AuditFixture.fixtureOther]\`"
  trap - EXIT
  wait "$cert" || { cat "$work/certificate.out"; exit 1; }
  cat "$work/certificate.out"
  run_case theorem Theorem.lean AsmExtern/AuditFixture.lean . lean \
    "the theorem \`AsmExtern.AuditFixture.fixtureLemma\` depends on the axiom(s) [AsmExtern.AuditFixture.fixtureCheat]"
}

bg lean lean_cases
bg clean src_clean
bg sorry src_sorry
bg native src_native
bg extern-source src_extern
bg implemented-by-source src_implemented_by
bg stale src_stale
collect

