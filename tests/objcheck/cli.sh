#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests the `asm_extern_objcheck` executable on the fixtures in this directory: the emitter's
# output for `double` is accepted against its expected-object record, and the same source with one
# immediate changed (an emitter fault the record does not share) is rejected. Run from the package
# root after `lake build`.
set -euo pipefail

here=tests/objcheck
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
check=.lake/build/bin/asm_extern_objcheck

for f in double double_fault; do
  as --64 -mx86-used-note=no --fatal-warnings -o "$work/$f.o" "$here/$f.s"
done

"$check" "$here/double.json" "$work/double.o"

if "$check" "$here/double.json" "$work/double_fault.o" 2> "$work/err"; then
  echo "FAIL: the faulty object was accepted"
  exit 1
fi
expected='asm_extern: object check failed for `asm_extern_double`: instruction 2 decodes as `addq $-4, %rax`, but the certificate has `addq $-5, %rax`'
if [ "$(cat "$work/err")" != "$expected" ]; then
  echo "FAIL: unexpected message:"
  cat "$work/err"
  exit 1
fi
echo "ok: the faulty object is rejected: $(cat "$work/err")"

# A record with an unknown field is an error, not ignored.
sed 's/"version": 1,/"version": 1, "extra": 0,/' "$here/double.json" > "$work/extra.json"
if "$check" "$work/extra.json" "$work/double.o" 2> "$work/err"; then
  echo "FAIL: a record with an unknown field was accepted"
  exit 1
fi
grep -qF 'unknown field `extra`' "$work/err"
echo "ok: unknown fields are rejected"

# Usage errors exit with 2.
set +e
"$check" "$here/double.json" > /dev/null 2>&1
code=$?
set -e
[ "$code" -eq 2 ] || { echo "FAIL: usage error exited with $code"; exit 1; }
echo "ok: usage error"
echo "all objcheck CLI checks passed"
