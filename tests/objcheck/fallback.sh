#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# The object check of an in-place routine, which has a fallback symbol (`Expected.inPlace`): the one admitted
# relocation, `R_X86_64_PLT32` against the fallback symbol at the displacement of the one jump to
# it, addend -4, as GNU `as` emits it for `jmp F`. Each rejected case names the
# change to the checker that would let it through (the mutant it kills). Run from the package
# root after `lake build`.
set -euo pipefail
cd "$(dirname "$0")"
check=../../.lake/build/bin/asm_extern_objcheck
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
fail=0
F=asm_extern__fallback_foo
# `obj NAME BODY`: the routine with BODY (lines of instructions) assembled into `$t/NAME.o`.
obj() {
  python3 -I -c 'import sys; print(open(sys.argv[1]).read().replace("@BODY@", sys.argv[2]), end="")' \
    fallback/routine.s.in "$2" > "$t/$1.s"
  as --64 -mx86-used-note=no --fatal-warnings -o "$t/$1.o" "$t/$1.s"
}
accept() { # NAME JSON
  if "$check" "fallback/$2.json" "$t/$1.o" > "$t/out" 2>&1; then echo "ok: $1"
  else echo "FAIL: $1 was rejected: $(cat "$t/out")"; fail=1; fi
}
reject() { # NAME JSON MESSAGE
  local rc=0
  "$check" "fallback/$2.json" "$t/$1.o" > "$t/out" 2>&1 || rc=$?
  if [ "$rc" = 1 ] && grep -qF -- "$3" "$t/out"; then echo "ok: $1"
  else echo "FAIL: $1 (exit $rc, expected \`$3\`): $(cat "$t/out")"; fail=1; fi
}
# The fast path and the stub `.Lfb: jmp F`, which the guard's `jne .Lfb` reaches. `stub BODY`: the
# routine with BODY in place of the stub's jump.
stub() {
  printf '\tcmpl\t$1, (%%rdi)\n\tjne\t.Lfb\n\tmovq\t%%rdi, %%rax\n\tjmp\t.Ldone\n.Lfb:\n%s\n.Ldone:\n\tret' "$1"
}
jmpF=$'\tjmp\t'"$F"
# The jump's displacement, written out so that the relocation can be changed.
jmp_raw() { printf '\t.byte\t0xe9\n%s\n\t.long\t0' "$1"; }

# Accepted: the stub's `jmp F`.
obj stub "$(stub "$jmpF")"
accept stub stub
# The same bytes and relocation from an explicit `.reloc`, as the cases below build them.
obj reloc "$(stub "$(jmp_raw $'\t.reloc\t., R_X86_64_PLT32, '"$F"'-4')")"
accept reloc stub

# Rejected. A record without a fallback symbol still admits no relocation at all
# (mutant: the relocation is admitted whether or not the record declares a fallback).
sed 's/^\taddq\t$-5, %rax$/&\n\t.reloc\t.-1, R_X86_64_NONE, asm_extern__fallback_foo/' double.s > "$t/double_reloc.s"
as --64 -mx86-used-note=no --fatal-warnings -o "$t/double_reloc.o" "$t/double_reloc.s"
rc=0; "$check" double.json "$t/double_reloc.o" > "$t/out" 2>&1 || rc=$?
if [ "$rc" = 1 ] && grep -qF 'unexpected section `.rela.text.asm_extern_double`' "$t/out"; then
  echo "ok: no-fallback"; else echo "FAIL: no-fallback (exit $rc): $(cat "$t/out")"; fail=1; fi
# A record whose jump to the fallback symbol is `jne F`, and the object GNU `as` makes of it
# (mutant: `Profile.jumpsTo` also accepts a `jcc`).
obj jne $'\tcmpl\t$1, (%rdi)\n\tjne\t'"$F"$'\n\tmovq\t%rdi, %rax\n\tret'
reject jne jne 'must be the target of a direct `jmp` (not a conditional jump)'
# The stub's jump assembled as `jne F` (`0f 85 rel32`, relocated at its last 4 bytes) for a
# record with `jmp F` (mutant: the byte check still admits `0f 8x rel32`).
obj jcc-bytes "$(stub $'\t.byte\t0x0f, 0x85\n\t.reloc\t., R_X86_64_PLT32, '"$F"$'-4\n\t.long\t0')"
reject jcc-bytes stub 'is not a `jmp` with a 4-byte displacement and no prefix (`e9 rel32`)'
# A record with a fallback symbol requires the relocation (mutant: the relocation is optional).
obj missing "$(stub $'\t.byte\t0xe9, 0, 0, 0, 0')"
reject missing stub 'the object must have exactly one section `.rela.text.asm_extern_foo`'
# A second relocation, a data relocation against the symbol in the constants (mutant: only the
# first entry of the relocation section is read).
obj second "$(stub "$jmpF")"$'\n\t.quad\t'"$F"
reject second stub_const 'is not one relocation entry'
# (The same constant without its relocation is accepted.)
obj const "$(stub "$jmpF")"$'\n\t.quad\t0'
accept const stub_const
# The relocation at the byte after the displacement (mutant: its offset is not compared).
obj offset "$(stub "$(jmp_raw $'\t.reloc\t.+1, R_X86_64_PLT32, '"$F"'-4')")"
reject offset stub 'does not follow the instruction it relocates'
# Addend -8 (mutant: the addend is not compared). The jump would land 4 bytes before `F`.
obj addend "$(stub "$(jmp_raw $'\t.reloc\t., R_X86_64_PLT32, '"$F"'-8')")"
reject addend stub 'does not have the addend -4'
# A data relocation in place of the jump's, `R_X86_64_PC32` at the same offset and addend
# (mutant: the type is not compared).
obj data "$(stub "$(jmp_raw $'\t.reloc\t., R_X86_64_PC32, '"$F"'-4')")"
reject data stub 'has type 2, not R_X86_64_PLT32'
# A different undefined symbol (mutant: the symbol's name is not compared).
obj other "$(stub $'\tjmp\tasm_extern__fallback_bar')"
reject other stub 'is not `asm_extern__fallback_foo`'
# A record whose guard compares a register, not the reference count: admitted by the fallback
# check alone, not by the in-place one (mutant: the object check calls `admitsFallback` where the
# record declares an owned register, instead of `admitsInPlace`).
sed 's|\["Instr.regular", \["Width.W64"\], \["Width.W32"\], \["Operation.cmp", \["Width.W32"\], \["RegOrMem.mem", \["AddrExpr.mk", \["Option.some", \["RegOrRip.reg", \["Reg64.rdi"\]\]\], \["Option.none"\], \["ConstExpr.int64", {"int64": "0"}\]\]\]|["Instr.regular", ["Width.W64"], ["Width.W64"], ["Operation.cmp", ["Width.W64"], ["RegOrMem.reg", ["Reg.low", ["Reg64.rdi"], ["Width.W64"]]]|' \
  fallback/stub.json > "$t/noguard.json"
grep -qF '"RegOrMem.reg", ["Reg.low", ["Reg64.rdi"], ["Width.W64"]]], ["Operand.imm"' "$t/noguard.json"
printf '\tcmpq\t$1, %%rdi\n\tjne\t.Lfb\n\tmovq\t%%rdi, %%rax\n\tjmp\t.Ldone\n.Lfb:\n%s\n.Ldone:\n\tret' \
  "$jmpF" > "$t/noguard.body"
obj noguard "$(cat "$t/noguard.body")"
rc=0; "$check" "$t/noguard.json" "$t/noguard.o" > "$t/out" 2>&1 || rc=$?
if [ "$rc" = 1 ] && grep -qF 'instruction 0 must be the guard `cmpl $1, (%rdi)`' "$t/out"; then
  echo "ok: noguard"; else echo "FAIL: noguard (exit $rc): $(cat "$t/out")"; fail=1; fi
# A record with a fallback symbol and no owned register (mutant: `owned` is optional, and the
# record is checked as a plain routine with a fallback).
sed 's/ "owned": \["Reg64.rdi"\],//' fallback/stub.json > "$t/noowned.json"
rc=0; "$check" "$t/noowned.json" "$t/stub.o" > "$t/out" 2>&1 || rc=$?
if [ "$rc" != 0 ] && grep -qF 'owned' "$t/out"; then
  echo "ok: noowned"; else echo "FAIL: noowned (exit $rc): $(cat "$t/out")"; fail=1; fi
exit $fail
