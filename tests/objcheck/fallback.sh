#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# The object check of a routine with a fallback symbol (`Expected.fallback`): the one admitted
# relocation, `R_X86_64_PLT32` against the fallback symbol at the displacement of the one jump to
# it, addend -4, as GNU `as` emits it for `jne F` and `jmp F`. Each rejected case names the
# change to the checker that would let it through (the mutant it kills). Run from the package
# root after `lake build`.
set -euo pipefail
cd "$(dirname "$0")"
check=../../.lake/build/bin/asm_extern_objcheck
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
fail=0
F=asm_extern_fallback_foo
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
head=$'\tcmpq\t$1, %rdi'
tail=$'\tmovq\t%rdi, %rax\n\tret'
# The jump's displacement, written out so that the relocation can be changed.
jne_raw() { printf '\t.byte\t0x0f, 0x85\n%s\n\t.long\t0' "$1"; }

# Accepted: `jne F`, and `jmp F` (whose displacement is one byte earlier in the instruction).
obj jne "$head"$'\n\tjne\t'"$F"$'\n'"$tail"
accept jne jne
obj jmp "$head"$'\n\tjmp\t'"$F"$'\n'"$tail"
accept jmp jmp
# The same bytes and relocation from an explicit `.reloc`, as the cases below build them.
obj reloc "$head"$'\n'"$(jne_raw $'\t.reloc\t., R_X86_64_PLT32, '"$F"'-4')"$'\n'"$tail"
accept reloc jne

# Rejected. A record without a fallback symbol still admits no relocation at all
# (mutant: the relocation is admitted whether or not the record declares a fallback).
sed 's/^\taddq\t$-5, %rax$/&\n\t.reloc\t.-1, R_X86_64_NONE, asm_extern_fallback_foo/' double.s > "$t/double_reloc.s"
as --64 -mx86-used-note=no --fatal-warnings -o "$t/double_reloc.o" "$t/double_reloc.s"
rc=0; "$check" double.json "$t/double_reloc.o" > "$t/out" 2>&1 || rc=$?
if [ "$rc" = 1 ] && grep -qF 'unexpected section `.rela.text.asm_extern_double`' "$t/out"; then
  echo "ok: no-fallback"; else echo "FAIL: no-fallback (exit $rc): $(cat "$t/out")"; fail=1; fi
# A record with a fallback symbol requires the relocation (mutant: the relocation is optional).
obj missing "$head"$'\n\t.byte\t0x0f, 0x85, 0, 0, 0, 0\n'"$tail"
reject missing jne 'the object must have exactly one section `.rela.text.asm_extern_foo`'
# A second relocation, a data relocation against the symbol in the constants (mutant: only the
# first entry of the relocation section is read).
obj second "$head"$'\n\tjne\t'"$F"$'\n'"$tail"$'\n\t.quad\t'"$F"
reject second jne_const 'is not one relocation entry'
# (The same constant without its relocation is accepted.)
obj const "$head"$'\n\tjne\t'"$F"$'\n'"$tail"$'\n\t.quad\t0'
accept const jne_const
# The relocation at the byte after the displacement (mutant: its offset is not compared).
obj offset "$head"$'\n'"$(jne_raw $'\t.reloc\t.+1, R_X86_64_PLT32, '"$F"'-4')"$'\n'"$tail"
reject offset jne 'does not follow the instruction it relocates'
# Addend -8 (mutant: the addend is not compared). The jump would land 4 bytes before `F`.
obj addend "$head"$'\n'"$(jne_raw $'\t.reloc\t., R_X86_64_PLT32, '"$F"'-8')"$'\n'"$tail"
reject addend jne 'does not have the addend -4'
# A data relocation in place of the jump's, `R_X86_64_PC32` at the same offset and addend
# (mutant: the type is not compared).
obj data "$head"$'\n'"$(jne_raw $'\t.reloc\t., R_X86_64_PC32, '"$F"'-4')"$'\n'"$tail"
reject data jne 'has type 2, not R_X86_64_PLT32'
# A different undefined symbol (mutant: the symbol's name is not compared).
obj other "$head"$'\n\tjne\tasm_extern_fallback_bar\n'"$tail"
reject other jne 'is not `asm_extern_fallback_foo`'
exit $fail
