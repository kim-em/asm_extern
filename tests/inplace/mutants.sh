#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Mutants of the in-place routines `zeroFirst` (`tests/AsmExternTests/InPlace.lean`), `addN`
# (`tests/AsmExternTests/AddN.lean`) and `subN` (`tests/AsmExternTests/SubN.lean`) in the checked
# copy of the test executable `asm_extern_demo`, each killed by the runtime checks of
# `tests/AsmExternTests/Main.lean`. The routines start with the guard `cmpl $1, (%rdi)`
# (`83 3f 01`) and `jne` to the stub (`75 rel8`); each mutant patches the image, which the image
# check would reject, and the patched copy must fail the named check.
# Run from the repository root after `lake run asm_extern_imagecheck asm_extern_demo`.
set -euo pipefail
cd "$(dirname "$0")/../.."
img=.lake/build/asm_extern/image/exe/asm_extern/asm_extern_demo/elf/asm_extern_demo
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
fail=0
# The unpatched copy passes every check of the routines.
"$img" > "$t/out" 2>&1 || true
if grep -q '^FAIL: zeroFirst\|^FAIL: addN\|^FAIL: subN' "$t/out" ||
   ! grep -qF 'ok: zeroFirst multi-threaded: value' "$t/out" ||
   ! grep -qF 'ok: addN prototype: value' "$t/out" ||
   ! grep -qF 'ok: subN prototype: value' "$t/out"; then
  echo "FAIL: the checked image does not pass the checks of zeroFirst, addN and subN"; fail=1
fi
# No core files from the mutants that crash.
ulimit -c 0
# `mutant NAME CHECK PATCH...`: the image with each PATCH applied to the routine `$sym` must fail
# the check CHECK, or with CHECK = `SIGSEGV:LINE`, die of a segmentation fault with LINE the last
# line of its output (the checks flush each line), so that a crash elsewhere does not count. A
# PATCH `OFF:HEX` sets the byte at `$sym` + OFF to HEX; `jmp:OFF:TGT` points the `jmp rel32` at
# `$sym` + OFF at TGT.
mutant() {
  local name=$1 want=$2 rc=0
  shift 2
  cp "$img" "$t/$name"
  for p in "$@"; do
    case $p in
      jmp:*) python3 -I tests/image-fixture/elfpatch.py jmp-to "$t/$name" "$t/$name" "$sym:${p#jmp:}" ;;
      *) python3 -I tests/image-fixture/elfpatch.py byte "$t/$name" "$t/$name" "$sym:$p" ;;
    esac
  done
  chmod +x "$t/$name"
  "$t/$name" > "$t/out" 2>&1 || rc=$?
  if { [ "${want%%:*}" = SIGSEGV ] && [ "$rc" = 139 ] &&
       [ "$(tail -n 1 "$t/out")" = "${want#SIGSEGV:}" ]; } ||
     { [ "$rc" != 0 ] && grep -qF "FAIL: $want " "$t/out"; }; then echo "ok: $name (fails \`$want\`)"
  else echo "FAIL: $name survives (exit $rc, expected \`$want\`)"; fail=1; fi
}
sym=asm_extern_AsmExternTests_InPlace_zeroFirst
# The guard's `jne` made `jmp`: the fallback is always taken, so the exclusive array is copied.
mutant always-fallback "zeroFirst exclusive: in place" 3:eb
# The guard compares with 2: the exclusive array is copied.
mutant cmp2 "zeroFirst exclusive: in place" 2:02
# The `jne` made `jl` (count below 1): a shared array (count 2) is updated in place.
mutant jl "zeroFirst shared: original unchanged" 3:7c
# The `jne` made `jg` (count above 1): a persistent array (count 0) is updated in place. The
# array, a closed term, is static data in a read-only segment, so the store faults.
mutant jg "SIGSEGV:ok: zeroFirst shared: copied = true" 3:7f
# The guard made `cmpl $0` and `jge` (count 0 or more): only a multi-threaded array (a negative
# count) is updated in place; the exclusive one is copied, which the multi-threaded checks do not
# see.
mutant mt "zeroFirst multi-threaded: original unchanged" 2:00 3:7d
sym=asm_extern_AsmExternTests_AddN_addN
# The guard's `jne` made `jmp`: the fallback is always taken, so the exclusive array is copied.
mutant addN-always-fallback "addN exclusive: in place" 3:eb
# The `jne` made `jl`: a shared array (count 2) is updated in place.
mutant addN-jl "addN shared: original unchanged" 3:7c
# The guard compares with 2: the arrays that the aliasing callers pass with count 2 are updated
# in place, so the result is the input.
mutant addN-cmp2 "addN caller a a a: copied" 2:02
# The `jne` made `jg`: a persistent array (count 0), a closed term in the writable heap, is
# updated in place.
mutant addN-jg "addN persistent: original unchanged" 3:7f
# A wrong argument register: `subq $8, %rax` (`48 83 e8 08`, at +0x11) made `subq $8, %rcx`
# (ModRM `e9`): `rax` keeps `m_size`, and the carry in, `rcx`, loses 8. For a carry in of 0 the
# borrow takes the fallback, which then sees a nonzero carry in.
mutant addN-sub-rcx "addN short x: value" 19:e9
# The saved pointer restored to the wrong register: `popq %rax` (`58`, at +0x6f) made
# `popq %rdi` (`5f`), so the routine returns the carry limb, 0 or 1, in place of the array: the
# address check fails, and the next use of the result faults.
mutant addN-pop-rdi "SIGSEGV:FAIL: addN exclusive: in place = false, expected true" 111:5f
# The stub (`jmp rel32`, at +0x5a) aimed at `addN.proto._boxed`, which has the closure ABI: it
# reads the raw carry in `rcx` as a boxed `UInt64`, so the first fallback (the shared case, carry
# 1) loads from address 9 and faults.
mutant addN-boxed "SIGSEGV:ok: addN exclusive, carry in: value = true" jmp:90:lp_asm__extern_AsmExternTests_AddN_addN_proto___boxed
sym=asm_extern_AsmExternTests_SubN_subN
# The program of `subN` is that of `addN` with `sbbq` in the loop, so the offsets are the same.
mutant subN-always-fallback "subN exclusive: in place" 3:eb
mutant subN-jl "subN shared: original unchanged" 3:7c
mutant subN-cmp2 "subN caller a a a: copied" 2:02
mutant subN-jg "subN persistent: original unchanged" 3:7f
# For a borrow in of 0 the clobbered `rcx` takes the fallback with a nonzero borrow in.
mutant subN-sub-rcx "subN short x: value" 19:e9
# The loop's `sbbq %r8, %rax` (`4c 19 c0`, at +0x43) made `adcq %r8, %rax` (`4c 11 c0`).
mutant subN-adc "subN exclusive: value" 68:11
mutant subN-pop-rdi "SIGSEGV:FAIL: subN exclusive: in place = false, expected true" 111:5f
# The stub aimed at `subN.proto._boxed`: the first fallback (the shared case, borrow in 1) faults.
mutant subN-boxed "SIGSEGV:ok: subN exclusive, borrow in: value = true" jmp:90:lp_asm__extern_AsmExternTests_SubN_subN_proto___boxed
exit $fail
