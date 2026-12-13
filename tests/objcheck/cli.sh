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
expected='asm_extern: object check failed for `asm_extern_double`: instruction 2 decodes as `addq $-4, %rax`, but the literal has `addq $-5, %rax`'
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

# The aggregate check (`--aggregate`): the `ld -r` output of checked objects is accepted, and the
# member record is written only then.
"$check" --evidence "$work/double.evidence.json" "$here/double.json" "$work/double.o" > /dev/null
ld -r -o "$work/agg.o" "$work/double.o"
"$check" --aggregate "$work/members.json" "$work/agg.o" "$work/double.evidence.json"
grep -qF '"memberSha256"' "$work/members.json"
echo "ok: the aggregate of the checked object is accepted"

# expect_agg_fail NAME MESSAGE AGGREGATE EVIDENCE...
expect_agg_fail() {
  local name=$1 msg=$2; shift 2
  rm -f "$work/members.json"
  if "$check" --aggregate "$work/members.json" "$@" 2> "$work/err"; then
    echo "FAIL: $name: the aggregate was accepted"; exit 1
  fi
  grep -qF -- "$msg" "$work/err" || { echo "FAIL: $name: unexpected message:"; cat "$work/err"; exit 1; }
  [ ! -e "$work/members.json" ] || { echo "FAIL: $name: a member record was written"; exit 1; }
  echo "ok: $name: $(cat "$work/err")"
}

# A member replaced after it was checked: its digest is no longer the evidence's.
cp "$work/double.o" "$work/double.o.orig"
cp "$work/double_fault.o" "$work/double.o"
expect_agg_fail "replaced member" "but its evidence records" "$work/agg.o" "$work/double.evidence.json"
cp "$work/double.o.orig" "$work/double.o"
# An aggregate of other bytes than the checked ones.
ld -r -o "$work/agg_fault.o" "$work/double_fault.o"
expect_agg_fail "other bytes" 'are not the checked bytes of `asm_extern_double`' \
  "$work/agg_fault.o" "$work/double.evidence.json"
# An aggregate without the routine.
note='\t.section\t.note.gnu.property,"a",@note\n\t.p2align\t3\n\t.long\t4\n\t.long\t16\n\t.long\t5\n\t.asciz\t"GNU"\n\t.long\t0xc0000002\n\t.long\t4\n\t.long\t2\n\t.p2align\t3\n'
printf ".section .note.GNU-stack,\"\",@progbits\n$note" > "$work/empty.s"
as --64 -mx86-used-note=no --fatal-warnings -o "$work/empty.o" "$work/empty.s"
expect_agg_fail "missing routine" 'the aggregate must have exactly one section' \
  "$work/empty.o" "$work/double.evidence.json"
# An aggregate with an extra section.
printf ".section .text.extra,\"ax\",@progbits\nnop\n.section .note.GNU-stack,\"\",@progbits\n$note" > "$work/extra.s"
as --64 -mx86-used-note=no --fatal-warnings -o "$work/extra.o" "$work/extra.s"
ld -r -o "$work/agg_extra.o" "$work/double.o" "$work/extra.o"
expect_agg_fail "extra section" 'unexpected section `.text.extra`' \
  "$work/agg_extra.o" "$work/double.evidence.json"

# The SHSTK property note (docs/soundness.md §9.5). `ld -r` keeps it only if every member has it:
# an aggregate with an unmarked member loses it, and is rejected.
printf '.section .note.GNU-stack,"",@progbits\n' > "$work/unmarked.s"
as --64 -mx86-used-note=no --fatal-warnings -o "$work/unmarked.o" "$work/unmarked.s"
ld -r -o "$work/agg_unmarked.o" "$work/double.o" "$work/unmarked.o"
expect_agg_fail "unmarked member" 'the aggregate must have exactly one section `.note.gnu.property`' \
  "$work/agg_unmarked.o" "$work/double.evidence.json"
# The empty object of a module without routines carries the note too, and is accepted alone; without
# the note it is rejected.
"$check" --aggregate "$work/members.json" "$work/empty.o" > /dev/null
echo "ok: the empty object with the SHSTK note is accepted"
expect_agg_fail "unmarked empty object" 'the aggregate must have exactly one section `.note.gnu.property`' \
  "$work/unmarked.o"
# A note that is present but not exactly the SHSTK note (IBT and SHSTK) is rejected too.
printf ".section .note.GNU-stack,\"\",@progbits\n$(printf "$note" | sed '9s/2$/3/')\n" > "$work/ibtnote.s"
as --64 -mx86-used-note=no --fatal-warnings -o "$work/ibtnote.o" "$work/ibtnote.s"
readelf -nW "$work/ibtnote.o" | grep -qF 'x86 feature: IBT, SHSTK'
expect_agg_fail "wrong note" 'of the aggregate is not exactly the SHSTK property note' "$work/ibtnote.o"
# Two marked routines aggregate into one note with the SHSTK property.
sed 's/asm_extern_double/asm_extern_double2/g' "$here/double.s" > "$work/double2.s"
as --64 -mx86-used-note=no --fatal-warnings -o "$work/double2.o" "$work/double2.s"
sed 's/asm_extern_double/asm_extern_double2/g' "$here/double.json" > "$work/double2.json"
"$check" --evidence "$work/double2.evidence.json" "$work/double2.json" "$work/double2.o" > /dev/null
ld -r -o "$work/agg2.o" "$work/double.o" "$work/double2.o"
"$check" --aggregate "$work/members.json" "$work/agg2.o" "$work/double.evidence.json" \
  "$work/double2.evidence.json" > /dev/null
readelf -nW "$work/agg2.o" | grep -qF 'x86 feature: SHSTK'
echo "ok: an aggregate of two marked routines keeps the SHSTK note"

# Usage errors exit with 2.
set +e
"$check" "$here/double.json" > /dev/null 2>&1
code=$?
set -e
[ "$code" -eq 2 ] || { echo "FAIL: usage error exited with $code"; exit 1; }
echo "ok: usage error"
echo "all objcheck CLI checks passed"
