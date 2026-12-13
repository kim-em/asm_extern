#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Regression fixtures from adversarial testing (`adversary/`): crafted objects that an earlier
# version of `asm_extern_objcheck` accepted. Each must now be rejected (exit status 1).
#
# - fa1–fa5c: prefixes that LLVM's printer hides and that change the length or meaning of a
#   branch (`66` with rel16 or a short displacement, `66 f3`, `66 48`).
# - fa6, fa6b: instructions longer than 15 bytes (redundant segment prefixes).
# - fa7: an `ar` archive holding the checked object and a second member that also defines the
#   symbol (the original repro used an LLVM bitcode member, which a linker picked instead).
set -euo pipefail
cd "$(dirname "$0")"
root=$(cd ../.. && pwd)
check="$root/.lake/build/bin/asm_extern_objcheck"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
fail=0
expect_reject() { # name json obj pattern
  local out rc=0
  out=$("$check" "$2" "$3" 2>&1) || rc=$?
  if [ "$rc" = 1 ] && grep -qF -- "$4" <<<"$out"; then echo "ok: $1"
  else echo "FAIL: $1 (exit $rc, expected \`$4\`): $out"; fail=1; fi
}
for s in adversary/fa*.s; do
  n=$(basename "$s" .s)
  as --64 -mx86-used-note=no --fatal-warnings -o "$t/$n.o" "$s"
done
for n in fa1_jcc_66_rexw_rel16 fa2_jcc_66_rel16 fa3_jcc_66_f3_rel32 fa4_jmp_near_66 \
    fa5_jmp_short_66 fa5b_jcc_short_66 fa5c_jrcxz_66; do
  expect_reject "$n" "adversary/$n.json" "$t/$n.o" "takes no prefixes"
done
for n in fa6_overlong_ret fa6b_overlong_add; do
  expect_reject "$n" "adversary/$n.json" "$t/$n.o" "longer than 15 bytes"
done
# The member on its own is accepted; inside an archive it is not.
"$check" adversary/fa7_archive_member.json "$t/fa7_archive_member.o" >/dev/null \
  && echo "ok: fa7 member alone" || { echo "FAIL: fa7 member alone is rejected"; fail=1; }
printf '\t.text\n\t.globl\tasm_extern_t\nasm_extern_t:\n\tmovl\t$1337, %%eax\n\tret\n' > "$t/evil.s"
as --64 -o "$t/evil.o" "$t/evil.s"
(cd "$t" && ar rcs fa7_archive.o evil.o fa7_archive_member.o)
expect_reject fa7_archive adversary/fa7_archive_member.json "$t/fa7_archive.o" \
  "does not start with the ELF magic"
exit $fail
