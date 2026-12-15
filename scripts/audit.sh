#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# The audit of PLAN.md ("Testing and CI"):
#
#   sorry   no `sorry` (or `admit`) outside the allowed files below;
#   native  no `native_decide`, `bv_decide` or `ofReduceBool` (and their relatives, see
#           scripts/audit_sources.py) anywhere;
#   axioms  `#print axioms` of every spec and certificate in the library, the tests, the
#           examples (examples/) and the downstream fixture, and of every theorem of the library:
#           only `propext`, `Classical.choice` and `Quot.sound` (the `asm_extern_audit`
#           executable);
#   extern  no `@[extern]` or `@[implemented_by]` on any declaration of the library, other than
#           the attribute's own output and the overrides Lean itself generates (the same
#           executable), and no `extern` or `implemented_by` token in the library's code (the
#           `override` source check).
#
# The source checks (sorry, native, override) scan every tracked file except Markdown (prose, which
# discusses the rules), the manual's SubVerso records in manual/highlighted/ (JSON renderings of
# files scanned here) and the audit's own files (this script, scripts/audit_sources.py, and the
# negative fixtures in tests/audit/, which must contain what they test). In Lean files, comments
# and literal text are skipped. The Lean checks (axioms, extern) need a built tree: `lake build`
# here and in tests/downstream.
#
#   scripts/audit.sh [--root DIR] [--only sources|lean]
#
# --root DIR       check the sources and the module list of the tree DIR instead of this
#                  repository (the Lean checks still run in this repository's build, under
#                  `lake env`); used by tests/audit/run.sh on a copy with one fixture added,
#                  whose module it has built.
# --only CHECKS    run only the source checks or only the Lean checks.
set -euo pipefail

repo="$(cd "$(dirname "$0")/.." && pwd)"
root="$repo"
only=""
while [ $# -gt 0 ]; do
  case "$1" in
    --root) root="$(cd "$2" && pwd)"; shift 2 ;;
    --only) only="$2"; shift 2 ;;
    *) echo "usage: scripts/audit.sh [--root DIR] [--only sources|lean]" >&2
       exit 2 ;;
  esac
done

# The files allowed to contain `sorry`, with why. Each must still contain one.
#
# The rejection fixtures: `#guard_msgs` tests of the attribute's refusal of a spec proved by
# `sorry`.
REJECTION_FIXTURES=(
  tests/AsmExternTests/Errors.lean
)
# The challenge setup files of example 3, distributed with `sorry`s for the agent to fill in
# (tests/challenge/setup.sh checks that they fail with exactly the expected messages).
CHALLENGE_SETUP_FILES=(
  Challenge/RSqrt/Fast.lean
  Challenge/Cbrt/Exact.lean
)
# The messages those setup files must fail with, which quote them.
CHALLENGE_EXPECTED_MESSAGES=(
  tests/challenge/Fast.expected
  tests/challenge/Exact.expected
)
# The setup files of the form of the contracts not in use (`Challenge.Check.form`), kept under
# `docs/` for comparison; nothing builds them (tests/challenge/other-form.sh checks them).
CHALLENGE_OTHER_FORM_SETUP_FILES=(
  docs/example3-rational/RSqrt/Fast.lean
  docs/example3-rational/Cbrt/Exact.lean
)
# Manual chapters whose prose names `sorry` (the introduction and the agent-challenge chapter; the
# Lean code they elaborate builds with `warningAsError`, so a real `sorry` there fails the build),
# and the placeholder stand-in solution file the agent chapter shows until the runs are done
# (never built).
MANUAL_FILES=(
  manual/Manual/Intro.lean
  manual/Manual/Agent.lean
  manual/placeholders/RSqrtFastSolved.lean
)

# The audit's own files, which name the forbidden tokens or contain them on purpose.
is_audit_file() {
  case "$1" in
    scripts/audit.sh|scripts/audit_sources.py|tests/audit/*) return 0 ;;
    *) return 1 ;;
  esac
}

list_files() {
  if git -C "$root" rev-parse --show-toplevel > /dev/null 2>&1 \
      && [ "$(git -C "$root" rev-parse --show-toplevel)" = "$root" ]; then
    git -C "$root" ls-files
  else
    (cd "$root" && find . -path ./.git -prune -o -name .lake -prune -o -type f -print | sed 's|^\./||')
  fi
}

failed=0

if [ "$only" != "lean" ]; then
  echo "== audit: sources (sorry, native, override) in $root"
  allow=()
  for f in "${REJECTION_FIXTURES[@]}" ${CHALLENGE_SETUP_FILES[@]+"${CHALLENGE_SETUP_FILES[@]}"} \
      "${CHALLENGE_OTHER_FORM_SETUP_FILES[@]}" "${CHALLENGE_EXPECTED_MESSAGES[@]}" "${MANUAL_FILES[@]}"; do
    allow+=(--allow-sorry "$f")
  done
  if ! list_files | while read -r f; do
      is_audit_file "$f" && continue
      # Markdown is prose; manual/highlighted/ holds SubVerso's records of files scanned here.
      case "$f" in *.md|manual/highlighted/*.json) continue ;; esac
      printf '%s\n' "$f"
    done | python3 -I "$repo/scripts/audit_sources.py" "$root" "${allow[@]}" \
      --library AsmExtern.lean --library AsmExtern/ --library AsmExternTools/; then
    failed=1
  fi
fi

# The module names of the Lean files under `$1/$2` matching the paths `$3…`, relative to
# `$1/$2`.
modules() {
  local tree="$1" base="$2"; shift 2
  (cd "$tree/$base" && for p in "$@"; do
     [ -e "$p" ] || continue
     if [ -d "$p" ]; then find "$p" -name '*.lean'; else echo "$p"; fi
   done) | sed 's|^\./||; s|\.lean$||; s|/|.|g' | sort
}

# The modules of every example, examples/NAME/**.lean (relative to examples/NAME), in tree `$1`.
example_modules() {
  local d
  for d in "$1"/examples/*/; do
    [ -d "$d" ] || continue
    modules "$1" "examples/$(basename "$d")" .
  done | grep -vx 'lakefile' || true
}

if [ "$only" != "sources" ]; then
  audit_exe="$repo/.lake/build/bin/asm_extern_audit"
  lib_mods="$(modules "$root" . AsmExtern.lean AsmExtern AsmExternTools)"
  test_mods="$(modules "$root" tests AsmExternTests)"
  # The examples: each is a library of this package whose source directory is examples/NAME.
  example_mods="$(example_modules "$root")"
  ds_mods="$(modules "$root" tests/downstream MyLib Downstream Main.lean Checks.lean)"
  # Every module of this repository's lists is built (the executable roots are not default
  # targets); a fixture module of `--root` is built by its caller.
  build_targets() {
    for m in $1; do
      if printf '%s\n' $2 | grep -qxF "$m"; then printf '+%s\n' "$m"; fi
    done
  }
  repo_mods="$(modules "$repo" . AsmExtern.lean AsmExtern AsmExternTools)
$(modules "$repo" tests AsmExternTests)
$(example_modules "$repo")"
  repo_ds="$(modules "$repo" tests/downstream MyLib Downstream Main.lean Checks.lean)"
  # shellcheck disable=SC2046
  (cd "$repo" && lake build asm_extern_audit $(build_targets "$lib_mods $test_mods $example_mods" "$repo_mods") \
    > /dev/null)
  # shellcheck disable=SC2046
  (cd "$repo/tests/downstream" && lake build $(build_targets "$ds_mods" "$repo_ds") > /dev/null)

  args=()
  for m in $lib_mods; do args+=(--library "$m"); done
  echo "== audit: axioms and overrides of the library and the tests"
  for m in $test_mods; do args+=(--module "$m"); done
  if ! (cd "$repo" && lake env "$audit_exe" --require-certificates "${args[@]}"); then
    failed=1
  fi

  echo "== audit: axioms of the examples"
  args=()
  for m in $example_mods; do args+=(--module "$m"); done
  if ! (cd "$repo" && lake env "$audit_exe" --require-certificates "${args[@]}"); then
    failed=1
  fi

  echo "== audit: axioms of the downstream fixture"
  args=()
  for m in $ds_mods; do args+=(--module "$m"); done
  if ! (cd "$repo/tests/downstream" && lake env "$audit_exe" --require-certificates \
      "${args[@]}"); then
    failed=1
  fi
fi

if [ "$failed" -ne 0 ]; then
  echo "audit: FAILED" >&2
  exit 1
fi
echo "audit: passed"
