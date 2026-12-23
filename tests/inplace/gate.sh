#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# The CPU feature gate of `mul1`, `addmul1` and `submul1` (`tests/AsmExternTests/Mul1.lean`,
# `AddMul1.lean`, `SubMul1.lean`) in the checked copy of the test executable `asm_extern_demo`.
# Each routine starts with the guard `cmpl $1, (%rdi)` and `jne` (`83 3f 01 75 rel8`), then the
# gate `cmpb $0, flag(%rip)` (`80 3d disp32 00`, the displacement at +7) and `je` (`74 rel8`, at
# +12). The flag object's initializer `asm_extern__cpu_init` (`AsmExtern.CpuFlags`) stores the
# flags with `movb` at +0x23 (`asm_extern__cpu_bmi2`), +0x29 (`asm_extern__cpu_adx`) and +0x31
# (`asm_extern__cpu_bmi2_adx`), 6 bytes each.
#
# 1. The image check rejects copies of the checked image with the flags or the gates changed.
# 2. The runtime checks of `tests/AsmExternTests/Main.lean` expect each routine's path to follow
#    its flag, as `/proc/cpuinfo` or `ASM_EXTERN_FLAGS` gives it. A copy whose initializer returns
#    at once (flags 0) passes them with `ASM_EXTERN_FLAGS` saying so (the fallback is taken), and
#    fails them without (the flag, not the CPU, decides). SDE is not used: the slow path is
#    exercised by this copy.
# 3. Mutants of the gate, each killed by those checks: the gate removed, a gate that reads another
#    set's flag, and `jne` for `je`.
# 0. The flag object the build links is `AsmExtern.CpuFlags.object`, and it is `source` assembled on
#    the host, up to the assembler's version: the same disassembly, relocations and symbols.
# Run from the repository root after `lake run asm_extern_imagecheck asm_extern_demo`, on a CPU
# with BMI2 and ADX. Each copy of the image is 150 MB or so, so the copies are under /var/tmp and
# removed when done with.
set -euo pipefail
cd "$(dirname "$0")/../.."
dir=.lake/build/asm_extern/image/exe/asm_extern/asm_extern_demo
img=$dir/elf/asm_extern_demo
check=.lake/build/bin/asm_extern_imagecheck
patch="python3 -I tests/image-fixture/elfpatch.py"
t=$(mktemp -d -p /var/tmp)
trap 'rm -rf "$t"' EXIT
fail=0
init=asm_extern__cpu_init
mul1=asm_extern_AsmExternTests_Mul1_mul1
addmul1=asm_extern_AsmExternTests_AddMul1_addmul1
submul1=asm_extern_AsmExternTests_SubMul1_submul1
grep -qw bmi2 /proc/cpuinfo && grep -qw adx /proc/cpuinfo ||
  { echo "FAIL: this CPU lacks BMI2 or ADX, which the mutants below need"; exit 1; }

# 0. The flag object.
objcheck=.lake/build/bin/asm_extern_objcheck
"$objcheck" --write-flags "$t/fixed.o"
"$objcheck" --write-flags-source "$t/flags.s"
if cmp -s .lake/build/asm_extern/cpu_flags.o "$t/fixed.o"; then echo "ok: flag object built"
else echo "FAIL: the built flag object is not AsmExtern.CpuFlags.object"; fail=1; fi
# The flags of `AsmExtern.Emit.asFlags`, with which every routine is assembled.
as --64 -mx86-used-note=no --fatal-warnings -o "$t/host.o" "$t/flags.s"
for o in fixed host; do
  { llvm-objdump -d -r --no-show-raw-insn "$t/$o.o" | tail -n +3
    llvm-readelf -S -s -r --notes "$t/$o.o" | grep -v '^File: '; } > "$t/$o.txt"
done
if cmp -s "$t/fixed.txt" "$t/host.txt"; then echo "ok: flag object assembles from its source"
else echo "FAIL: the flag object differs from its source assembled here:"; diff "$t/fixed.txt" "$t/host.txt" || true; fail=1; fi
if llvm-objdump -d "$t/fixed.o" | grep -q cpuid; then echo "ok: flag object disassembles"
else echo "FAIL: the flag object does not disassemble"; fail=1; fi

# 1. The image check. `request NAME IMAGE [KEY=JSON]...`: the checked request for IMAGE, with the
# given fields replaced.
request() {
  local name=$1 image=$2
  shift 2
  python3 -I - "$dir/request.json" "$t/$name.json" "$image" "$t/$name.report" "$@" <<'EOF'
import json, sys
src, dst, image, report, *kv = sys.argv[1:]
r = json.load(open(src))
r["image"], r["report"] = image, report
for x in kv:
    k, v = x.split("=", 1)
    r[k] = json.loads(v)
json.dump(r, open(dst, "w"))
EOF
}
# `reject NAME MESSAGE`: the image check of request NAME fails with MESSAGE.
reject() {
  local rc=0
  "$check" "$t/$1.json" > "$t/out" 2>&1 || rc=$?
  if [ "$rc" = 1 ] && grep -qF -- "$2" "$t/out"; then echo "ok: $1"
  else echo "FAIL: $1 (exit $rc, expected \`$2\`): $(cat "$t/out")"; fail=1; fi
  rm -f "$t/$1"
}
request checked "$img"
if "$check" "$t/checked.json" > "$t/out" 2>&1; then echo "ok: checked"
else echo "FAIL: checked: $(cat "$t/out")"; fail=1; fi
# The gate of `mul1` one byte off, at `asm_extern__cpu_adx` (mutant: the gate's displacement is
# compared as the linker's and not resolved).
$patch rel32 "$img" "$t/gate-disp" "$mul1:7:1"
request gate-disp "$t/gate-disp"
reject gate-disp "the gate of \`$mul1\` reads"
# A changed byte of the initializer (mutant: its bytes are not compared).
$patch byte "$img" "$t/init-byte" "$init:5:84"
request init-byte "$t/init-byte"
reject init-byte "bytes of \`$init\` differ from the flag object at offset 5"
# The initializer's first store one byte off (mutant: its stores are not resolved).
$patch rel32 "$img" "$t/init-store" "$init:37:1"
request init-store "$t/init-store"
reject init-store "the store of \`$init\` at offset 37 resolves to"
# `.init_array` pointing one byte into the initializer (mutant: `.init_array` is not read).
$patch init-array "$img" "$t/init-array" "$init"
request init-array "$t/init-array"
reject init-array "does not hold \`$init\`"
# A flag of size 2 (mutant: the flags' symbols are not checked).
$patch sym-size "$img" "$t/flag-size" asm_extern__cpu_bmi2
request flag-size "$t/flag-size"
reject flag-size "the flag \`asm_extern__cpu_bmi2\` is not an STT_OBJECT of size 1"
# The request without the flag object (mutant: the flags of an image are accepted from anywhere).
request no-flags "$img" 'flags=null'
reject no-flags "which is not the flag object"
# A flag object with other bytes (mutant: the flag object is accepted by its path).
cp .lake/build/asm_extern/cpu_flags.o "$t/cpu_flags.o"
python3 -I -c 'import sys; b = bytearray(open(sys.argv[1], "rb").read()); b[0x41] ^= 1; open(sys.argv[1], "wb").write(b)' "$t/cpu_flags.o"
request other-flags "$img" "flags=\"$t/cpu_flags.o\""
reject other-flags "is not the fixed object"

# 2. The runtime checks. `run NAME IMAGE ENV`: the gated checks of IMAGE pass with ENV
# (`ASM_EXTERN_FLAGS`), and nothing else fails.
gated='^FAIL: \(mul1\|addmul1\|submul1\) '
run() {
  local rc=0
  ASM_EXTERN_FLAGS=$3 "$2" > "$t/out" 2>&1 || rc=$?
  if [ "$rc" = 0 ] && grep -qF 'ok: submul1 short x: copied' "$t/out"; then echo "ok: $1"
  else echo "FAIL: $1 (exit $rc): $(grep '^FAIL' "$t/out" | head -n 5)"; fail=1; fi
}
# `mutant NAME IMAGE ENV CHECK`: IMAGE fails CHECK with ENV.
mutant() {
  local rc=0
  ASM_EXTERN_FLAGS=$3 "$2" > "$t/out" 2>&1 || rc=$?
  if [ "$rc" != 0 ] && grep -qF "FAIL: $4" "$t/out"; then echo "ok: $1 (fails \`$4\`)"
  else echo "FAIL: $1 survives (exit $rc, expected \`$4\`)"; fail=1; fi
}
closed=bmi2=0,adx=0,bmi2_adx=0
run unchanged "$img" ""
# The flags forced to 0: the initializer returns at once (`c3`).
$patch byte "$img" "$t/flag0" "$init:0:c3"
chmod +x "$t/flag0"
run flag0 "$t/flag0" "$closed"
# The same copy, checked against the CPU's flags: the fallback is taken although the CPU has
# BMI2 and ADX, so the flag decides.
mutant flag0-cpu "$t/flag0" "" "mul1 exclusive: path follows the flag (in place)"

# 3. Mutants of the gate. `je` (at +12) removed (two `nop`s): the fast path runs with the flag 0.
for r in mul1 addmul1 submul1; do
  sym=${!r}
  $patch byte "$t/flag0" "$t/$r-nogate" "$sym:12:90"
  $patch byte "$t/$r-nogate" "$t/$r-nogate" "$sym:13:90"
  chmod +x "$t/$r-nogate"
  mutant "$r-gate-removed" "$t/$r-nogate" "$closed" "$r exclusive: path follows the flag (fallback)"
  rm -f "$t/$r-nogate"
  # `je` made `jne`: the fallback is taken when the flag is 1, and the fast path when it is 0.
  $patch byte "$img" "$t/$r-jne" "$sym:12:75"
  chmod +x "$t/$r-jne"
  mutant "$r-jne" "$t/$r-jne" "" "$r exclusive: path follows the flag (in place)"
  rm -f "$t/$r-jne"
done
# The wrong flag. With only `asm_extern__cpu_bmi2` 0 (its store made `nop`s), `mul1` takes the
# fallback; reading `asm_extern__cpu_bmi2_adx` (2 bytes further) instead, it takes the fast path.
cp "$img" "$t/bmi2-0"
for i in 35 36 37 38 39 40; do $patch byte "$t/bmi2-0" "$t/bmi2-0" "$init:$i:90"; done
chmod +x "$t/bmi2-0"
run bmi2-0 "$t/bmi2-0" bmi2=0
$patch rel32 "$t/bmi2-0" "$t/mul1-flag" "$mul1:7:2"
chmod +x "$t/mul1-flag"
mutant mul1-wrong-flag "$t/mul1-flag" bmi2=0 "mul1 exclusive: path follows the flag (fallback)"
rm -f "$t/flag0" "$t/bmi2-0" "$t/mul1-flag"
# With only `asm_extern__cpu_bmi2_adx` 0, `addmul1` and `submul1` reading
# `asm_extern__cpu_bmi2` (2 bytes before) take the fast path.
cp "$img" "$t/both-0"
for i in 49 50 51 52 53 54; do $patch byte "$t/both-0" "$t/both-0" "$init:$i:90"; done
chmod +x "$t/both-0"
run both-0 "$t/both-0" bmi2_adx=0
for r in addmul1 submul1; do
  sym=${!r}
  $patch rel32 "$t/both-0" "$t/$r-flag" "$sym:7:-2"
  chmod +x "$t/$r-flag"
  mutant "$r-wrong-flag" "$t/$r-flag" bmi2_adx=0 "$r exclusive: path follows the flag (fallback)"
  rm -f "$t/$r-flag"
done
exit $fail
