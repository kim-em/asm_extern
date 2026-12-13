#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Build fixtures of docs/soundness.md §13 for the reader, the facet and the configuration checks.
# Each case is a library of this package; its `asm_extern.o` facet must succeed, or fail with the
# expected message. Run from this directory, after `lake build` in the repository root.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
restore() {
  cp "$work/f.s.orig" Needs/f.s 2>/dev/null || true
  cp "$work/g.s.orig" NoNeeds/g.s 2>/dev/null || true
  cp "$work/EmitterFault.lean.orig" Cases/EmitterFault.lean 2>/dev/null || true
  rm -rf "$work"
}
trap restore EXIT
cp Needs/f.s "$work/f.s.orig"
cp NoNeeds/g.s "$work/g.s.orig"
cp Cases/EmitterFault.lean "$work/EmitterFault.lean.orig"
fail=0

# expect_ok NAME TARGET...
expect_ok() {
  local name=$1; shift
  if lake build "$@" > "$work/$name.log" 2>&1; then
    echo "ok: $name builds"
  else
    echo "FAIL: $name does not build:"; cat "$work/$name.log"; fail=1
  fi
}

# expect_fail NAME MESSAGE TARGET... (the message must appear verbatim in the build output)
expect_fail() {
  local name=$1 msg=$2; shift 2
  if lake build "$@" > "$work/$name.log" 2>&1; then
    echo "FAIL: $name builds, but must fail with: $msg"; fail=1
  elif grep -qF -- "$msg" "$work/$name.log"; then
    echo "ok: $name fails: $msg"
  else
    echo "FAIL: $name fails, but without the message: $msg"; cat "$work/$name.log"; fail=1
  fi
}

facet() { echo "+Cases.$1:asm_extern.o"; }

# --- Accepted ------------------------------------------------------------------------------------
expect_ok Ok "$(facet Ok)"
expect_ok AllowedFlags "$(facet AllowedFlags)"

# --- Correspondence (§8.3) ----------------------------------------------------------------------
expect_fail JointFault \
  'asm_extern: the certificate type of `Cases.JointFault.f` does not match its manifest (directive 2)' \
  "$(facet JointFault)"
expect_fail WrongPrototype \
  'asm_extern: `Cases.WrongPrototype.f` is defined as `AsmExternalTests.Inc.inc_prototype`, but its manifest records the prototype `AsmExternalTests.Inc.prog`' \
  "$(facet WrongPrototype)"
expect_fail DropCertificate \
  'asm_extern: `Cases.DropCertificate.f` is registered as `asm_extern_Cases_DropCertificate_f`, which uses the reserved prefix `asm_extern_`, but has no certificate' \
  "$(facet DropCertificate)"
expect_fail ReservedPrefix \
  'asm_extern: `Cases.ReservedPrefix.x` is registered as `asm_extern_x`, which uses the reserved prefix `asm_extern_`, but has no certificate' \
  "$(facet ReservedPrefix)"
expect_fail ForbiddenAxiom \
  'asm_extern: the certificate `Cases.ForbiddenAxiom.f._asm_verified` depends on the axiom `Cases.ForbiddenAxiom.cheat`' \
  "$(facet ForbiddenAxiom)"

# --- Signatures (§10) and the object check (§9.2), in the build ---------------------------------
expect_fail PerturbSignature \
  'asm_extern: the final signature of `Cases.PerturbSignature.f` is `(UInt64, owned) → UInt64`, but the manifest expects `(UInt64, borrowed) → UInt64`' \
  "$(facet PerturbSignature)"
expect_fail PerturbPrototype \
  'asm_extern: the C prototype of `asm_extern_Cases_PerturbPrototype_f` in PerturbPrototype.c is `uint64_t asm_extern_Cases_PerturbPrototype_f(uint64_t);`, but the manifest expects `uint32_t asm_extern_Cases_PerturbPrototype_f(uint64_t);`' \
  "$(facet PerturbPrototype)"
# First without the fault, so that the faulty build below starts from an up-to-date object whose
# certificate and inventory it does not change: only the recorded source differs, and the facet
# must still rebuild and check the object.
sed -i 's/emitterFault true/emitterFault false/' Cases/EmitterFault.lean
expect_ok EmitterFault-clean "$(facet EmitterFault)"
cp "$work/EmitterFault.lean.orig" Cases/EmitterFault.lean
expect_fail EmitterFault \
  'asm_extern: object check failed for `asm_extern_Cases_EmitterFault_f`: instruction 2 decodes as `addq $2, %rax`, but the literal has `addq $1, %rax`' \
  "$(facet EmitterFault)"
# Nothing is written as evidence for an object that failed the check.
if ls .lake/build/asm_extern/Cases.EmitterFault/*.evidence.json > /dev/null 2>&1; then
  echo "FAIL: evidence was written for an object that failed the check"; fail=1
else
  echo "ok: no evidence for the faulty object"
fi

# --- The supported configuration (§3.4) ---------------------------------------------------------
expect_fail Llvm 'asm_extern: the LLVM backend is not supported (C backend only)' "$(facet Llvm)"
expect_fail WeakMabi 'asm_extern: `weakLeancArgs` must be empty (library `WeakMabi` has `-mabi=ms`)' \
  "$(facet WeakMabi)"
expect_fail DefineFlag 'asm_extern: C compiler option `-Dasm_extern_foo=other` is not allowed' \
  "$(facet DefineFlag)"
expect_fail WrapLink 'asm_extern: `moreLinkArgs` must be empty (library `WrapLink` has `-Wl,--wrap=asm_extern_foo`)' \
  "$(facet WrapLink)"
# A cross-target C compiler: the toolchain's own clang, targeting AArch64.
clang="$(lean --print-prefix)/bin/clang"
printf '#!/bin/sh\nexec "%s" --target=aarch64-unknown-linux-gnu "$@"\n' "$clang" > "$work/aarch64-cc"
chmod +x "$work/aarch64-cc"
LEAN_CC="$work/aarch64-cc" expect_fail CrossTarget \
  'asm_extern: target `aarch64-unknown-linux-gnu` is not supported (x86-64 Linux LP64 SysV, C backend only)' \
  "$(facet Ok)"
# Any `LEAN_CC`, even one for the right target.
LEAN_CC="$clang" expect_fail LeanCc 'asm_extern: `LEAN_CC` must be unset' "$(facet Ok)"

# --- The reader: exact parts (§8.2) -------------------------------------------------------------
# A build result that lost the `.olean.private` part of a `module` fails closed, naming the module
# and the part. The reader is run directly on the facet's request, with the part removed.
expect_ok Ok-again "$(facet Ok)"
private=.lake/build/lib/lean/Cases/Ok.olean.private
mv "$private" "$work/Ok.olean.private"
if ../../.lake/build/bin/asm_extern_read .lake/build/asm_extern/lib/Ok/request.json \
    "$work/out" > "$work/missing.log" 2>&1; then
  echo "FAIL: the reader accepted a module without its .olean.private part"; fail=1
elif grep -qF 'asm_extern: module `Cases.Ok`: the part `.olean.private`' "$work/missing.log" &&
    grep -qF 'is missing' "$work/missing.log"; then
  echo "ok: missing part: $(cat "$work/missing.log")"
else
  echo "FAIL: unexpected message:"; cat "$work/missing.log"; fail=1
fi
mv "$work/Ok.olean.private" "$private"

# --- include_asm inputs (§11): fixtures 9a and 9b -----------------------------------------------
evidence=.lake/build/asm_extern/Needs.F/asm_extern_Needs_f.evidence.json
lake build needs_demo > "$work/9a-1.log" 2>&1 || { cat "$work/9a-1.log"; exit 1; }
before=$(lake exe needs_demo 2>/dev/null)
bytes1=$(grep '"bytes"' "$evidence")
cp Needs/f.v2 Needs/f.s
lake build needs_demo > "$work/9a-2.log" 2>&1 || { cat "$work/9a-2.log"; exit 1; }
after=$(lake exe needs_demo 2>/dev/null)
bytes2=$(grep '"bytes"' "$evidence")
if ! grep -q 'Built Needs.F' "$work/9a-2.log"; then
  echo "FAIL: 9a: editing f.s did not re-elaborate Needs.F"; cat "$work/9a-2.log"; fail=1
elif [ "$bytes1" = "$bytes2" ]; then
  echo "FAIL: 9a: the object bytes did not change"; fail=1
elif [ "$before" != "$after" ]; then
  echo "FAIL: 9a: the output changed:"; echo "$before"; echo "$after"; fail=1
else
  echo "ok: 9a: Needs.F re-elaborated, object bytes changed ($bytes1 -> $bytes2), same output"
fi
cp "$work/f.s.orig" Needs/f.s

expect_ok 9b-first "+NoNeeds.G:asm_extern.o"
cp NoNeeds/g.v2 NoNeeds/g.s
expect_fail 9b 'asm_extern: `g.s` changed since `NoNeeds.G` was elaborated (sha256 ' "+NoNeeds.G:asm_extern.o"
grep -qF "Add the directory to the library's \`needs\` (see the manual)." "$work/9b.log" ||
  { echo "FAIL: 9b: no advice"; fail=1; }
cp "$work/g.s.orig" NoNeeds/g.s
expect_ok 9b-restored "+NoNeeds.G:asm_extern.o"

exit $fail
