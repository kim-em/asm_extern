#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Build fixtures for the reader, the facet and the configuration checks.
# Each case is a library of this package; its `asm_extern.o` facet must succeed, or fail with the
# expected message. Some cases change files left in `.lake` by an earlier build (the threat model
# includes such state), and are restored afterwards. Run from this directory, after `lake build`
# in the repository root.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
ir=.lake/build/ir/Cases
lib=.lake/build/lib/lean/Cases
# Files that cases change, saved here and restored on exit (also on failure or interruption).
saved=(Needs/f.s NoNeeds/g.s Cases/EmitterFault.lean)
restore() {
  for f in "${saved[@]}"; do
    [ -e "$work/saved/$f" ] && cp "$work/saved/$f" "$f"
  done
  for f in "$lib/Ok.olean" "$lib/Ok.olean.private" "$ir/Ok.c" "$ir/Ok.c.hash" "$ir/USizeOk.c" \
      "$ir/USizeOk.c.hash"; do
    [ -e "$work/saved/$f" ] && cp "$work/saved/$f" "$f"
  done
  # The copies of `in_copy`, and their processes if the script stops early.
  kill $(jobs -p) 2> /dev/null || true
  wait 2> /dev/null || true
  for c in "${copies[@]}"; do rm -rf "../.reader-fixture.$c"; done
  rm -rf "$work"
}
copies=()
trap restore EXIT
save() { mkdir -p "$work/saved/$(dirname "$1")"; cp "$1" "$work/saved/$1"; }
for f in "${saved[@]}"; do save "$f"; done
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

# check NAME CONDITION-COMMAND...
check() {
  local name=$1; shift
  if "$@"; then echo "ok: $name"; else echo "FAIL: $name"; fail=1; fi
}

# Whether the log NAME shows module M being elaborated (rather than replayed from the cache).
elaborated() { grep -qE "Built $2( |\$)" "$work/$1.log"; }

notf() { ! "$@"; }
facet() { echo "+Cases.$1:asm_extern.o"; }
hash_of() { printf %s "$(lean --run lake_hash.lean "$1")"; }

# Cases that need no configuration of their own and leave nothing that another case reads are
# built together, by one `lake build` of all their targets (`batch_run`): `batch_fail NAME MESSAGE
# TARGET` records a case of `expect_fail`, whose target is the `asm_extern.o` facet of the module
# of a library of its own. Each case must then fail in a job of its own (its module's, or its
# library's), with the message in that job's log, and no job that is not a case's may fail
# (tests/lake_batch.py).
batch=()
batch_fail() {
  local name=$1 msg=$2 target=$3 mod
  mod=${target#+}; mod=${mod%%:*}
  batch+=("$target")
  printf '%s\t%s %s\t%s\n' "$name" "$mod" "asm_extern_reader_fixture/${mod#Cases.}" "$msg" \
    >> "$work/batch.cases"
}
batch_run() {
  lake build "${batch[@]}" > "$work/batch.log" 2>&1 || true
  python3 -I ../lake_batch.py "$work/batch.log" "$work/batch.cases" || fail=1
}

# `in_copy NAME <<'CASE' … CASE`: run the shell code CASE in a copy of this directory, with its
# build as `snapshot` left it, in the background, at most `nproc` at a time; `collect` waits for
# them all and prints their output in order. The copy is a sibling of this directory, so that its
# paths to the repository (`require`, `packagesDir`) are this directory's, and it has its own
# Lake configuration (`-R`, `-K`). The code runs with the functions and variables of this script.
snapshot() { cp -a --reflink=auto . "$work/snapshot"; }
in_copy() {
  local name=$1 code
  code=$(cat)
  while [ "$(jobs -rp | wc -l)" -ge "$(nproc)" ]; do wait -n || true; done
  copies+=("$name")
  ( dir="../.reader-fixture.$name"
    rm -rf "$dir"; cp -a --reflink=auto "$work/snapshot" "$dir"; cd "$dir"
    fail=0
    eval "$code"
    echo "$fail" > "$work/copy.$name.status"
  ) > "$work/copy.$name.out" 2>&1 &
}
collect() {
  wait
  local c
  for c in "${copies[@]}"; do
    cat "$work/copy.$c.out"
    case "$(cat "$work/copy.$c.status" 2> /dev/null)" in
      0) ;;
      1) fail=1 ;;
      *) echo "FAIL: $c: the case stopped before its end"; fail=1 ;;
    esac
    rm -rf "../.reader-fixture.$c"
  done
}

# --- Accepted ------------------------------------------------------------------------------------
# `-R`: start from the default configuration (no `-K` option left by an earlier run). `USize`: the
# final signature of `Cases.USizeOk.f` has `USize`, and the C prototype `size_t`.
expect_ok "Ok, AllowedFlags, USizeOk, InPlaceOk" -R "$(facet Ok)" "$(facet AllowedFlags)" \
  "$(facet USizeOk)" "$(facet InPlaceOk)" "$(facet InPlaceBorrowedProto)"
# The record of the in-place routine names its fallback wrapper and the wrapper's C prototype.
check "InPlaceOk: the record names the wrapper" grep -qF \
  '"wrapper":{"cPrototype":"lean_object* asm_extern__fallback_Cases_InPlaceOk_f(lean_object*);","decl":["Cases","InPlaceOk","f","_asm_fallback"]}' \
  .lake/build/asm_extern/lib/InPlaceOk/modules/Cases.InPlaceOk.json

# --- Correspondence ------------------------------------------------------------------------------
batch_fail JointFault \
  'asm_extern: the certificate type of `Cases.JointFault.f` does not match its manifest (directive 2)' \
  "$(facet JointFault)"
batch_fail WrongPrototype \
  'asm_extern: `Cases.WrongPrototype.f` is defined as `AsmExternTests.Inc.inc.prototype`, but its manifest records the prototype `AsmExternTests.Inc.prog`' \
  "$(facet WrongPrototype)"
batch_fail DropCertificate \
  'asm_extern: `Cases.DropCertificate.f` is registered as `asm_extern_Cases_DropCertificate_f`, which uses the reserved prefix `asm_extern_`, but has no certificate' \
  "$(facet DropCertificate)"
batch_fail ReservedPrefix \
  'asm_extern: `Cases.ReservedPrefix.x` is registered as `asm_extern_x`, which uses the reserved prefix `asm_extern_`, but has no certificate' \
  "$(facet ReservedPrefix)"
batch_fail NonCanonical \
  'asm_extern: `Cases.NonCanonical.x` has the extern entry `" asm_extern_x"`, which is not a canonical C identifier' \
  "$(facet NonCanonical)"
batch_fail ExportPrefix \
  'asm_extern: `Cases.ExportPrefix.y` is exported as `asm_extern_y`, which uses the reserved prefix `asm_extern_`' \
  "$(facet ExportPrefix)"
# The reserved prefix in an export name is admitted only for the generated fallback wrapper
# `x._asm_fallback` of a certified in-place routine `x`, exported as the fallback symbol of `x`;
# the wrapper's compiled code calls no routine, and the prototype has no compiler override.
batch_fail FallbackOrphan \
  'asm_extern: `Cases.FallbackOrphan.x._asm_fallback` is exported as `asm_extern__fallback_Cases_FallbackOrphan_x`, but `Cases.FallbackOrphan.x` has no certificate' \
  "$(facet FallbackOrphan)"
batch_fail FallbackMisnamed \
  'asm_extern: `Cases.FallbackMisnamed.x._asm_fallback` is exported as `asm_extern__fallback_Cases_FallbackMisnamed_y`, but the fallback wrapper of `Cases.FallbackMisnamed.x` must be exported as `asm_extern__fallback_Cases_FallbackMisnamed_x`' \
  "$(facet FallbackMisnamed)"
batch_fail InPlaceUnexported \
  'asm_extern: `Cases.InPlaceUnexported.f` is an in-place routine, but `Cases.InPlaceUnexported.f._asm_fallback` is not exported as `asm_extern__fallback_Cases_InPlaceUnexported_f`' \
  "$(facet InPlaceUnexported)"
batch_fail FallbackCollision \
  'asm_extern: the fallback symbol `asm_extern__fallback_Cases_FallbackCollision_f` of `Cases.FallbackCollision.f` is already the export name of `Cases.FallbackCollision.g`' \
  "$(facet FallbackCollision)"
batch_fail FallbackNotInPlace \
  'asm_extern: `Cases.FallbackNotInPlace.f` is not an in-place routine, but `Cases.FallbackNotInPlace.f._asm_fallback` is exported' \
  "$(facet FallbackNotInPlace)"
batch_fail InPlaceLoop \
  'asm_extern: the compiled fallback wrapper `Cases.InPlaceLoop.f._asm_fallback` of `Cases.InPlaceLoop.f` calls the routine `Cases.InPlaceLoop.f` (Cases.InPlaceLoop.f._asm_fallback → Cases.InPlaceLoop.f)' \
  "$(facet InPlaceLoop)"
batch_fail InPlaceExternLoop \
  'asm_extern: the compiled fallback wrapper `Cases.InPlaceExternLoop.f._asm_fallback` calls the routine `Cases.InPlaceExternLoop.f` (Cases.InPlaceExternLoop.f._asm_fallback → Cases.InPlaceExternLoop.helper → Cases.InPlaceExternLoop.g → Cases.InPlaceExternLoop.f)' \
  "$(facet InPlaceExternLoop)"
batch_fail InPlaceOpaqueExtern \
  'asm_extern: the compiled fallback wrapper `Cases.InPlaceOpaqueExtern.f._asm_fallback` calls the routine `Cases.InPlaceOpaqueExtern.f` (Cases.InPlaceOpaqueExtern.f._asm_fallback → Cases.InPlaceOpaqueExtern.helper → Cases.InPlaceOpaqueExtern.g → Cases.InPlaceOpaqueExtern.f)' \
  "$(facet InPlaceOpaqueExtern)"
batch_fail InPlaceProtoOverride \
  'asm_extern: the prototype `Cases.InPlaceProtoOverride.proto` of the in-place routine `Cases.InPlaceProtoOverride.f` has a compiler override, `@[implemented_by Cases.InPlaceProtoOverride.evil]`' \
  "$(facet InPlaceProtoOverride)"
batch_fail InPlaceSquat \
  'asm_extern: `Cases.InPlaceSquat.g` is exported as `asm_extern__fallback_Cases_InPlaceSquat_f`, which uses the reserved prefix `asm_extern_`' \
  "$(facet InPlaceSquat)"
# An export entry added by hand, whose stored name is not an identifier.
batch_fail ExportRaw \
  'asm_extern: `Cases.ExportRaw.z` has the export name `«lean_z /*»`, which is not a single canonical C identifier' \
  "$(facet ExportRaw)"
batch_fail InlinePrefix \
  'asm_extern: `Cases.InlinePrefix.x` has an inline extern entry that mentions the reserved prefix `asm_extern_`' \
  "$(facet InlinePrefix)"
batch_fail InlineDigraph \
  'asm_extern: `Cases.InlineDigraph.trick` has an inline extern entry that contains `%:`, which is not allowed' \
  "$(facet InlineDigraph)"
batch_fail InlineHash \
  'asm_extern: `Cases.InlineHash.trick` has an inline extern entry that contains `#` other than an argument placeholder `#N`, which is not allowed' \
  "$(facet InlineHash)"
batch_fail InlineTrigraph \
  'asm_extern: `Cases.InlineTrigraph.trick` has an inline extern entry that contains `??=`, which is not allowed' \
  "$(facet InlineTrigraph)"
batch_fail InlineSplice \
  'asm_extern: `Cases.InlineSplice.trick` has an inline extern entry that contains a backslash, which is not allowed' \
  "$(facet InlineSplice)"
batch_fail InlineNewline \
  'asm_extern: `Cases.InlineNewline.trick` has an inline extern entry that contains a newline, which is not allowed' \
  "$(facet InlineNewline)"
batch_fail InlinePragma \
  'asm_extern: `Cases.InlinePragma.trick` has an inline extern entry that contains `_Pragma`, which is not allowed' \
  "$(facet InlinePragma)"
batch_fail InlineAsm \
  'asm_extern: `Cases.InlineAsm.trick` has an inline extern entry that contains `asm`, which is not allowed' \
  "$(facet InlineAsm)"
# An inline pattern must stay one C expression: the red team's pattern that closes the caller's
# function and declares a `weakref` alias of a routine, spelled in two string literals, and each
# rule alone.
batch_fail InlineStatement \
  'asm_extern: `Cases.InlineStatement.trick` has an inline extern entry that contains `{`, which is not allowed' \
  "$(facet InlineStatement)"
batch_fail InlineSemicolon \
  'asm_extern: `Cases.InlineSemicolon.trick` has an inline extern entry that contains `;`, which is not allowed' \
  "$(facet InlineSemicolon)"
batch_fail InlineString \
  'asm_extern: `Cases.InlineString.trick` has an inline extern entry that contains a string literal, which is not allowed' \
  "$(facet InlineString)"
batch_fail InlineAttribute \
  'asm_extern: `Cases.InlineAttribute.trick` has an inline extern entry that contains `__attribute__`, which is not allowed' \
  "$(facet InlineAttribute)"
batch_fail InlineParen \
  'asm_extern: `Cases.InlineParen.trick` has an inline extern entry that contains unbalanced parentheses, which is not allowed' \
  "$(facet InlineParen)"
# Modules imported from a library without the facet are checked as the library's own are.
batch_fail ClosureExtern \
  'asm_extern: `Sibling.BadExtern.badF` is registered as `asm_extern_Cases_Ok_f`, which uses the reserved prefix `asm_extern_`, but has no certificate' \
  "$(facet ClosureExtern)"
batch_fail ClosureInline \
  'asm_extern: `Sibling.BadInline.trick` has an inline extern entry that contains `%:`, which is not allowed' \
  "$(facet ClosureInline)"
batch_fail DropManifest \
  'asm_extern: `Cases.DropManifest.f` has a certificate `Cases.DropManifest.f._asm_verified` but no manifest' \
  "$(facet DropManifest)"
batch_fail DropExtern \
  'asm_extern: `Cases.DropExtern.f` has a certificate but no extern registration with the prefix `asm_extern_`' \
  "$(facet DropExtern)"
batch_fail ManifestOnly \
  'asm_extern: `Cases.ManifestOnly.f` has a manifest `Cases.ManifestOnly.f._asm_manifest` but no certificate' \
  "$(facet ManifestOnly)"
batch_fail ManifestDecl \
  'asm_extern: the manifest `Cases.ManifestDecl.f._asm_manifest` records the declaration `Cases.ManifestDecl.f.other`' \
  "$(facet ManifestDecl)"
batch_fail ManifestModule \
  'asm_extern: the manifest of `Cases.ManifestModule.f` records the module `Other.Module`, but it is in `Cases.ManifestModule`' \
  "$(facet ManifestModule)"
batch_fail ManifestCertificate \
  'asm_extern: the manifest of `Cases.ManifestCertificate.f` records the certificate `Cases.ManifestCertificate.f._asm_other`' \
  "$(facet ManifestCertificate)"
batch_fail ManifestSymbol \
  'asm_extern: the manifest of `Cases.ManifestSymbol.f` records the symbol `asm_extern_Cases_ManifestSymbol_f_other`, but `Cases.ManifestSymbol.f` maps to `asm_extern_Cases_ManifestSymbol_f`' \
  "$(facet ManifestSymbol)"
batch_fail ManifestCapabilities \
  'asm_extern: the manifest of `Cases.ManifestCapabilities.f` records the capabilities [bmi2], but its literal needs []' \
  "$(facet ManifestCapabilities)"
batch_fail ExternBackend \
  'asm_extern: `Cases.ExternBackend.f` must have exactly one extern entry, `standard all asm_extern_Cases_ExternBackend_f`' \
  "$(facet ExternBackend)"
batch_fail NonTheorem \
  'asm_extern: the certificate `Cases.NonTheorem.f._asm_verified` is not a theorem' \
  "$(facet NonTheorem)"
batch_fail USizeNoPremise \
  'asm_extern: the certificate type of `Cases.USizeNoPremise.f` does not match its manifest (the signature has `USize` or `ISize`, but it is not under `System.Platform.numBits = 64`)' \
  "$(facet USizeNoPremise)"
batch_fail ForbiddenAxiom \
  'asm_extern: the certificate `Cases.ForbiddenAxiom.f._asm_verified` depends on the axiom `Cases.ForbiddenAxiom.cheat`' \
  "$(facet ForbiddenAxiom)"
batch_fail CapabilityTriple \
  'asm_extern: the manifest of `Cases.CapabilityTriple.f` records the capabilities [bmi2], but `Cases.CapabilityTriple.f` is not an in-place routine: capability rows are admitted only in gated in-place routines' \
  "$(facet CapabilityTriple)"
# The attribute accepts it (its axiom check cannot see into a proof imported from a `module`), so
# the module elaborates; the reader then rejects the build.
expect_ok "ImportedAxiom elaborates" Cases.ImportedAxiom
batch_fail ImportedAxiom \
  'asm_extern: the certificate `Cases.ImportedAxiom.f._asm_verified` depends on the axiom `Cases.ImportedAxiomLemma.cheat`' \
  "$(facet ImportedAxiom)"
batch_fail DropInputs \
  'asm_extern: the manifest of `Cases.DropInputs.f` records the `include_asm` inputs [], but its spec reads [d.s]' \
  "$(facet DropInputs)"

# --- Signatures and the object check, in the build -----------------------------------------------
batch_fail PerturbSignature \
  'asm_extern: the manifest of `Cases.PerturbSignature.f` records the parameters as (borrowed), but the binders of `Cases.PerturbSignature.f` declare (owned)' \
  "$(facet PerturbSignature)"
batch_fail Lowering \
  'asm_extern: the final signature of `Cases.Lowering.f` is `(UInt64, owned) → UInt64`, but the manifest expects `(UInt64, borrowed) → UInt64`' \
  "$(facet Lowering)"
batch_fail FinalParam \
  'asm_extern: the final signature of `Cases.FinalParam.f` is `(UInt32, owned) → UInt64`, but the manifest expects `(UInt64, owned) → UInt64`' \
  "$(facet FinalParam)"
batch_fail FinalResult \
  'asm_extern: the final signature of `Cases.FinalResult.f` is `(UInt64, owned) → UInt32`, but the manifest expects `(UInt64, owned) → UInt64`' \
  "$(facet FinalResult)"
batch_fail PerturbPrototype \
  'asm_extern: the manifest of `Cases.PerturbPrototype.f` records the C prototype `uint32_t asm_extern_Cases_PerturbPrototype_f(uint64_t);`, but its final signature gives `uint64_t asm_extern_Cases_PerturbPrototype_f(uint64_t);`' \
  "$(facet PerturbPrototype)"
# The LLVM backend.
batch_fail Llvm 'asm_extern: the LLVM backend is not supported (C backend only)' "$(facet Llvm)"
batch_run

# --- The supported configuration -----------------------------------------------------------------
# Each case here needs a configuration or an environment of its own, so each runs in a copy of
# this directory (`in_copy`), in parallel with the next sections and with the others.
snapshot
# Each unsupported library option is set only under `-K cfg=<Library>` (the check covers every
# library of the package).
in_copy WeakArgs <<'CASE'
expect_fail WeakArgs 'asm_extern: `weakLeancArgs` must be empty (library `WeakArgs` has `-fno-builtin`)' \
  -R -K cfg=WeakArgs "$(facet WeakArgs)"
CASE
in_copy DefineFlag <<'CASE'
expect_fail DefineFlag 'asm_extern: C compiler option `-Dasm_extern_foo=other` is not allowed' \
  -R -K cfg=DefineFlag "$(facet DefineFlag)"
CASE
in_copy WrapLink <<'CASE'
expect_fail WrapLink 'asm_extern: `moreLinkArgs` must be empty (library `WrapLink` has `-Wl,--wrap=asm_extern_foo`)' \
  -R -K cfg=WrapLink "$(facet WrapLink)"
CASE
in_copy WeakLink <<'CASE'
expect_fail WeakLink 'asm_extern: `weakLinkArgs` must be empty (library `WeakLink` has `-Wl,-z,now`)' \
  -R -K cfg=WeakLink "$(facet WeakLink)"
CASE
in_copy ProbeM32 <<'CASE'
expect_fail ProbeM32 \
  'asm_extern: the configuration probe (LP64 x86-64 Linux) fails with the C flags of library `ProbeM32`' \
  -R -K cfg=ProbeM32 "$(facet ProbeM32)"
CASE
# A 32-bit `size_t` with 64-bit pointers: the probe's own `size_t` assertion (B7).
in_copy ProbeSizeT <<'CASE'
expect_fail ProbeSizeT 'asm_extern: size_t must be 64 bits' -R -K cfg=ProbeSizeT "$(facet ProbeSizeT)"
grep -qF 'asm_extern: the configuration probe (LP64 x86-64 Linux) fails with the C flags of library `ProbeSizeT`' \
  "$work/ProbeSizeT.log" || { echo "FAIL: ProbeSizeT: not reported by the probe"; fail=1; }
CASE
# A `size_t` typedef of 32 bits with `__SIZE_TYPE__` left at 64: an assertion on the macro would
# pass, so this fails only because the probe asserts on `size_t` itself.
in_copy ProbeTypedef <<'CASE'
expect_fail ProbeTypedef \
  "static assertion failed due to requirement 'sizeof(unsigned int) * 8 == 64': asm_extern: size_t must be 64 bits" \
  -R -K cfg=ProbeTypedef "$(facet ProbeTypedef)"
CASE
# `LAKE_OVERRIDE_LEAN` makes Lake select another Lean installation than the one it is co-located
# with, whose runtime the `numBits` check below would not measure.
in_copy LakeOverrideLean <<'CASE'
LAKE_OVERRIDE_LEAN=1 expect_fail LakeOverrideLean \
  'asm_extern: the environment variables `LAKE_OVERRIDE_LEAN` must be unset' -R "$(facet Ok)"
CASE
# A runtime whose `System.Platform.numBits` is not 64, simulated (the variable can only make the
# check fail).
in_copy NumBits <<'CASE'
ASM_EXTERN_TESTING_ASSUME_32BIT=1 expect_fail NumBits \
  'asm_extern: the toolchain'"'"'s Lean runtime reports `System.Platform.numBits = 32`, but the supported configuration requires 64' \
  -R "$(facet Ok)"
CASE
# A sibling library without the facet, with a macro that renames `Cases.Ok`'s routine in its own
# callers: the check of library `Ok` covers it.
in_copy SiblingFlag <<'CASE'
expect_fail SiblingFlag \
  'asm_extern: C compiler option `-Dasm_extern_Cases_Ok_f=evil_f` is not allowed (library `Sibling` has it in `moreLeancArgs`' \
  -R -K cfg=Sibling "$(facet Ok)"
CASE
in_copy PackageFlag <<'CASE'
expect_fail PackageFlag \
  'asm_extern: C compiler option `-DPKG_FLAG=1` is not allowed (package `asm_extern_reader_fixture` has it in `moreLeancArgs`' \
  -R -K pkgFlag=1 "$(facet Ok)"
CASE
in_copy ExecutableFlag <<'CASE'
expect_fail ExecutableFlag \
  'asm_extern: `weakLeancArgs` must be empty (executable `needs_demo` has `-mabi=ms`)' \
  -R -K exeFlag=1 "$(facet Ok)"
CASE
# Then `-R` starts again from the default configuration.
in_copy Bootstrap <<'CASE'
expect_fail Bootstrap \
  'asm_extern: package `asm_extern_reader_fixture` sets `bootstrap := true`, so Lake compiles its C against the headers in' \
  -R -K bootstrap=1 "$(facet Ok)"
expect_ok Ok-reconfigured -R "$(facet Ok)"
CASE
# A cross-target C compiler: the toolchain's own clang, targeting AArch64.
in_copy CrossTarget <<'CASE'
clang="$(lean --print-prefix)/bin/clang"
printf '#!/bin/sh\nexec "%s" --target=aarch64-unknown-linux-gnu "$@"\n' "$clang" > "$work/aarch64-cc"
chmod +x "$work/aarch64-cc"
LEAN_CC="$work/aarch64-cc" expect_fail CrossTarget \
  'asm_extern: target `aarch64-unknown-linux-gnu` is not supported (x86-64 Linux LP64 SysV, C backend only)' \
  "$(facet Ok)"
CASE
# Any `LEAN_CC`, even one that runs the toolchain's own `leanc` (the right target, and the probe
# compiles; `leanc` itself would run `LEAN_CC`, so the wrapper unsets it); and options passed
# through the environment.
in_copy LeanCc <<'CASE'
printf '#!/bin/sh\nunset LEAN_CC\nexec "%s" "$@"\n' "$(lean --print-prefix)/bin/leanc" > "$work/leanc-cc"
chmod +x "$work/leanc-cc"
LEAN_CC="$work/leanc-cc" expect_fail LeanCc 'asm_extern: the environment variables `LEAN_CC` must be unset' \
  "$(facet Ok)"
CASE
in_copy CccOverride <<'CASE'
CCC_OVERRIDE_OPTIONS='+-Dasm_extern_Cases_Ok_f=other' expect_fail CccOverride \
  'asm_extern: the environment variables `CCC_OVERRIDE_OPTIONS` must be unset' "$(facet Ok)"
CASE
# Other tools than GNU `as` and LLVM 15, on a warm build; each case has a directory of wrappers of
# its own.
in_copy OtherAs <<'CASE'
mkdir -p "$work/bin-OtherAs"
printf '#!/bin/sh\n[ "$1" = --version ] && { echo "Other assembler 1.0"; exit 0; }\nexec %s "$@"\n' \
  "$(command -v as)" > "$work/bin-OtherAs/as"
chmod +x "$work/bin-OtherAs/as"
PATH="$work/bin-OtherAs:$PATH" expect_fail OtherAs \
  'is not supported: it reports `Other assembler 1.0`, but the build requires GNU as' "$(facet Ok)"
CASE
in_copy OtherLlvm <<'CASE'
mkdir -p "$work/bin-OtherLlvm"
printf '#!/bin/sh\n[ "$1" = --version ] && { echo "LLVM version 14.0.6"; exit 0; }\nexec %s "$@"\n' \
  "$(command -v llvm-objdump)" > "$work/bin-OtherLlvm/llvm-objdump"
chmod +x "$work/bin-OtherLlvm/llvm-objdump"
PATH="$work/bin-OtherLlvm:$PATH" expect_fail OtherLlvm \
  "is not supported: it reports \`LLVM version 14.0.6\`, but the build requires LLVM 15's \`llvm-objdump\`" \
  "$(facet Ok)"
CASE
in_copy OtherLd <<'CASE'
mkdir -p "$work/bin-OtherLd"
printf '#!/bin/sh\n[ "$1" = --version ] && { echo "LLD 15.0.7 (compatible with GNU linkers)"; exit 0; }\nexec %s "$@"\n' \
  "$(command -v ld)" > "$work/bin-OtherLd/ld"
chmod +x "$work/bin-OtherLd/ld"
PATH="$work/bin-OtherLd:$PATH" expect_fail OtherLd \
  'is not supported: it reports `LLD 15.0.7 (compatible with GNU linkers)`, but the build requires GNU ld' \
  "$(facet Ok)"
CASE
in_copy OtherReadobj <<'CASE'
mkdir -p "$work/bin-OtherReadobj"
printf '#!/bin/sh\n[ "$1" = --version ] && { echo "LLVM version 16.0.6"; exit 0; }\nexec %s "$@"\n' \
  "$(command -v llvm-readobj)" > "$work/bin-OtherReadobj/llvm-readobj"
chmod +x "$work/bin-OtherReadobj/llvm-readobj"
PATH="$work/bin-OtherReadobj:$PATH" expect_fail OtherReadobj \
  "is not supported: it reports \`LLVM version 16.0.6\`, but the build requires LLVM 15's \`llvm-readobj\`" \
  "$(facet Ok)"
CASE

# The emitter fault, starting from a warm build of the same module without the fault: the
# elaboration is a cache hit before the edit, and the edit changes only the recorded source (not the
# inventory's routines, nor the C file). The facet still assembles and checks the new source.
sed -i 's/emitterFault true/emitterFault false/' Cases/EmitterFault.lean
expect_ok EmitterFault-clean "$(facet EmitterFault)"
expect_ok EmitterFault-warm "$(facet EmitterFault)"
check "EmitterFault-warm: no module was elaborated" notf elaborated EmitterFault-warm Cases.EmitterFault
routines() { python3 -c 'import json,sys; print(json.dumps(json.load(open(sys.argv[1]))["routines"]))' "$1"; }
routines .lake/build/asm_extern/lib/EmitterFault/inventory.json > "$work/inv-clean"
cp "$ir/EmitterFault.c" "$work/c-clean"
cp "$work/saved/Cases/EmitterFault.lean" Cases/EmitterFault.lean
expect_fail EmitterFault \
  'asm_extern: object check failed for `asm_extern_Cases_EmitterFault_f`: instruction 2 decodes as `addq $2, %rax`, but the literal has `addq $1, %rax`' \
  "$(facet EmitterFault)"
check "EmitterFault: the C file is unchanged" cmp -s "$ir/EmitterFault.c" "$work/c-clean"
# The reader's inventory of the faulty build (it is written before the object check fails).
check "EmitterFault: the inventory's routines are unchanged" \
  cmp -s <(routines .lake/build/asm_extern/lib/EmitterFault/inventory.json) "$work/inv-clean"
# Nothing is written as evidence for an object that failed the check.
check "EmitterFault: no evidence for the faulty object" \
  bash -c '! ls .lake/build/asm_extern/Cases.EmitterFault/*.evidence.json > /dev/null 2>&1'

# --- State left by earlier builds ----------------------------------------------------------------
okdir=.lake/build/asm_extern/Cases.Ok
okrec=.lake/build/asm_extern/lib/Ok/modules/Cases.Ok.json
expect_ok Ok-warm "$(facet Ok)"
good_bytes=$(grep '"bytes"' "$okdir/asm_extern_Cases_Ok_f.evidence.json")
cp "$okdir/asm_extern.o" "$work/Ok.agg"
# Substituted records, with a consistently changed source and literal (`addq $2`): the reader runs
# again and writes the audited records, so the routine is still `addq $1`.
sed -i 's/{"int64":"1"}/{"int64":"2"}/; s/addq\\u0009\$1/addq\\u0009$2/' "$okrec"
expect_ok Ok-substituted-records "$(facet Ok)"
check "substituted records are not used" \
  test "$(grep '"bytes"' "$okdir/asm_extern_Cases_Ok_f.evidence.json")" = "$good_bytes"
# A substituted aggregate and evidence: the facet checks and links again.
cp .lake/build/asm_extern/Cases.AllowedFlags/asm_extern.o "$okdir/asm_extern.o"
echo '{}' > "$okdir/asm_extern_Cases_Ok_f.evidence.json"
expect_ok Ok-substituted-aggregate "$(facet Ok)"
check "a substituted aggregate is replaced" cmp -s "$okdir/asm_extern.o" "$work/Ok.agg"
check "the member record has the aggregate's digest" \
  grep -qF "\"sha256\": \"$(sha256sum "$okdir/asm_extern.o" | cut -d' ' -f1)\"" "$okdir/members.json"
# A substituted `.olean` part (its Lake hash left as it was).
save "$lib/Ok.olean"
printf 'x' >> "$lib/Ok.olean"
expect_fail Ok-substituted-olean 'asm_extern: module `Cases.Ok`: the part `.olean`' "$(facet Ok)"
grep -qF 'differs from its build result' "$work/Ok-substituted-olean.log" ||
  { echo "FAIL: Ok-substituted-olean: unexpected message"; fail=1; }
cp "$work/saved/$lib/Ok.olean" "$lib/Ok.olean"
# A substituted C file: with its Lake hash left as it was, and then with the hash updated too, so
# that Lake uses it (the prototype line changed, removed, and duplicated).
save "$ir/Ok.c"; save "$ir/Ok.c.hash"
proto='uint64_t asm_extern_Cases_Ok_f(uint64_t);'
sed -i "s/^$proto\$/uint32_t asm_extern_Cases_Ok_f(uint64_t);/" "$ir/Ok.c"
expect_fail Ok-substituted-c 'asm_extern: the C file of `Cases.Ok`' "$(facet Ok)"
grep -qF 'differs from its build result' "$work/Ok-substituted-c.log" ||
  { echo "FAIL: Ok-substituted-c: unexpected message"; fail=1; }
hash_of "$ir/Ok.c" > "$ir/Ok.c.hash"
expect_fail C-prototype-changed \
  "asm_extern: the C prototype of \`asm_extern_Cases_Ok_f\` in Ok.c is \`uint32_t asm_extern_Cases_Ok_f(uint64_t);\`, but its final signature gives \`$proto\`" \
  "$(facet Ok)"
sed "/^$proto\$/d" "$work/saved/$ir/Ok.c" > "$ir/Ok.c"
hash_of "$ir/Ok.c" > "$ir/Ok.c.hash"
expect_fail C-prototype-missing 'asm_extern: Ok.c declares no C prototype for `asm_extern_Cases_Ok_f`' \
  "$(facet Ok)"
sed "s/^$proto\$/&\n&/" "$work/saved/$ir/Ok.c" > "$ir/Ok.c"
hash_of "$ir/Ok.c" > "$ir/Ok.c.hash"
expect_fail C-prototype-twice 'asm_extern: Ok.c declares `asm_extern_Cases_Ok_f` more than once' \
  "$(facet Ok)"
cp "$work/saved/$ir/Ok.c" "$ir/Ok.c"; cp "$work/saved/$ir/Ok.c.hash" "$ir/Ok.c.hash"
expect_ok Ok-restored "$(facet Ok)"
# The same for a `USize` routine: its C prototype is over `size_t`, and `uint64_t` (the same width
# on LP64, another C type) is not it.
save "$ir/USizeOk.c"; save "$ir/USizeOk.c.hash"
uproto='size_t asm_extern_Cases_USizeOk_f(size_t, size_t);'
sed -i "s/^$uproto\$/uint64_t asm_extern_Cases_USizeOk_f(uint64_t, uint64_t);/" "$ir/USizeOk.c"
hash_of "$ir/USizeOk.c" > "$ir/USizeOk.c.hash"
expect_fail C-prototype-usize \
  "asm_extern: the C prototype of \`asm_extern_Cases_USizeOk_f\` in USizeOk.c is \`uint64_t asm_extern_Cases_USizeOk_f(uint64_t, uint64_t);\`, but its final signature gives \`$uproto\`" \
  "$(facet USizeOk)"
cp "$work/saved/$ir/USizeOk.c" "$ir/USizeOk.c"; cp "$work/saved/$ir/USizeOk.c.hash" "$ir/USizeOk.c.hash"
expect_ok USizeOk-restored "$(facet USizeOk)"

# --- The reader: exact parts ---------------------------------------------------------------------
# The reader is run directly on the facet's request, changed.
reader=../../.lake/build/bin/asm_extern_read
request=.lake/build/asm_extern/lib/Ok/request.json
# expect_reader_fail NAME MESSAGE REQUEST
expect_reader_fail() {
  if "$reader" "$3" "$work/out" > "$work/$1.log" 2>&1; then
    echo "FAIL: $1: the reader accepted the request"; fail=1
  elif grep -qF -- "$2" "$work/$1.log"; then
    echo "ok: $1: $(head -n 1 "$work/$1.log")"
  else
    echo "FAIL: $1: unexpected message:"; cat "$work/$1.log"; fail=1
  fi
}
# A build result that lost the `.olean.private` part of a `module` fails closed, naming the module
# and the part.
save "$lib/Ok.olean.private"
rm "$lib/Ok.olean.private"
expect_reader_fail missing-part 'asm_extern: module `Cases.Ok`: the part `.olean.private`' "$request"
cp "$work/saved/$lib/Ok.olean.private" "$lib/Ok.olean.private"
# The wrong set of parts for the module's format.
python3 - "$request" "$work/parts.json" <<'EOF'
import json, sys
r = json.load(open(sys.argv[1]))
for m in r["modules"]:
    if m["module"] == ["Cases", "Ok"]:
        m["parts"] = [p for p in m["parts"] if p["kind"] != "olean.server"]
json.dump(r, open(sys.argv[2], "w"))
EOF
expect_reader_fail wrong-parts \
  "asm_extern: module \`Cases.Ok\`: expected the parts [olean, olean.server, olean.private] of a \`module\`" \
  "$work/parts.json"
# A dependency left out of the request is not found elsewhere (the reader does not use
# `LEAN_PATH`), even when `LEAN_PATH` has it.
python3 - "$request" "$work/nodep.json" <<'EOF'
import json, sys
r = json.load(open(sys.argv[1]))
r["modules"] = [m for m in r["modules"] if m["module"] != ["AsmExternTests", "Inc"]]
json.dump(r, open(sys.argv[2], "w"))
EOF
LEAN_PATH="$(cd ../.. && pwd)/.lake/build/lib/lean" \
  expect_reader_fail missing-dependency \
  "asm_extern: the library's modules cannot be imported from exactly the parts in the request" \
  "$work/nodep.json"

# --- include_asm inputs: fixtures 9a and 9b ------------------------------------------------------
evidence=.lake/build/asm_extern/Needs.F/asm_extern_Needs_f.evidence.json
lake build needs_demo > "$work/9a-1.log" 2>&1 || { cat "$work/9a-1.log"; exit 1; }
before=$(lake exe needs_demo 2>/dev/null)
bytes1=$(grep '"bytes"' "$evidence")
cp Needs/f.v2 Needs/f.s
lake build needs_demo > "$work/9a-2.log" 2>&1 || { cat "$work/9a-2.log"; exit 1; }
after=$(lake exe needs_demo 2>/dev/null)
bytes2=$(grep '"bytes"' "$evidence")
if ! elaborated 9a-2 Needs.F; then
  echo "FAIL: 9a: editing f.s did not re-elaborate Needs.F"; cat "$work/9a-2.log"; fail=1
elif [ "$bytes1" = "$bytes2" ]; then
  echo "FAIL: 9a: the object bytes did not change"; fail=1
elif [ "$before" != "$after" ]; then
  echo "FAIL: 9a: the output changed:"; echo "$before"; echo "$after"; fail=1
else
  echo "ok: 9a: Needs.F re-elaborated, object bytes changed ($bytes1 -> $bytes2), same output"
fi
cp "$work/saved/Needs/f.s" Needs/f.s

# 9b: primed until the module's elaboration is a cache hit; the edit is then not seen by Lake, and
# the facet's guard rejects the stale record.
expect_ok 9b-first "+NoNeeds.G:asm_extern.o"
expect_ok 9b-warm "+NoNeeds.G:asm_extern.o"
check "9b-warm: NoNeeds.G was not elaborated" notf elaborated 9b-warm NoNeeds.G
cp NoNeeds/g.v2 NoNeeds/g.s
expect_fail 9b 'asm_extern: `g.s` changed since `NoNeeds.G` was elaborated (sha256 ' "+NoNeeds.G:asm_extern.o"
check "9b: NoNeeds.G was not elaborated" notf elaborated 9b NoNeeds.G
grep -qF "Add the directory to the library's \`needs\` (see the manual)." "$work/9b.log" ||
  { echo "FAIL: 9b: no advice"; fail=1; }
cp "$work/saved/NoNeeds/g.s" NoNeeds/g.s
expect_ok 9b-restored "+NoNeeds.G:asm_extern.o"

# --- A library without the `asm_extern.o` facet --------------------------------------------------
# The link of an executable that imports its routine fails before the linker runs, with the lines to
# add to the lakefile, the library's name filled in.
expect_fail NoFacet 'asm_extern: `Cases.NoFacet` has `@[asm_extern]` routines, but the library `NoFacet` (package `asm_extern_reader_fixture`) does not build them: its `nativeFacets` do not include the facet `asm_extern.o`, so the executable `nofacet_app` would not link (`asm_extern_Cases_NoFacet_f` is undefined).' nofacet_app
grep -qxF 'lean_lib NoFacet where' "$work/NoFacet.log" ||
  { echo "FAIL: NoFacet: no lakefile lines"; fail=1; }
check "NoFacet: the linker did not run" notf grep -qE 'undefined (reference|symbol)' "$work/NoFacet.log"

collect
exit $fail
