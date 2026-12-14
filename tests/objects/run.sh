#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# The runtime-to-model fixture for borrowed `ByteArray`s, `FloatArray`s, `String`s and arrays of
# scalars (`docs/objects.md` §7), after `lake build`: `objects.c`, compiled against the
# toolchain's `lean.h` (with the system C compiler: it needs the C library's headers, which the
# toolchain's does not ship), linked by the toolchain's `leanc` with the object-checked aggregates
# of `FNV1a`, `AsmExternalTests.Objects` and `AsmExternalTests.Arrays` and with Lean's runtime,
# and run.
set -euo pipefail
cd "$(dirname "$0")/../.."
prefix="$(lean --print-prefix)"
cc="$prefix/bin/leanc"
fnv=.lake/build/asm_extern/FNV1a/asm_extern.o
objs=.lake/build/asm_extern/AsmExternalTests.Objects/asm_extern.o
arrs=.lake/build/asm_extern/AsmExternalTests.Arrays/asm_extern.o
for f in "$fnv" "$objs" "$arrs"; do
  [ -f "$f" ] || { echo "objects: $f is missing; run lake build first" >&2; exit 1; }
done
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
gen=(.lake/build/ir/FNV1a.c .lake/build/ir/AsmExternalTests/Objects.c
  .lake/build/ir/AsmExternalTests/Arrays.c)
pat='^[a-z0-9_]+ asm_extern_[A-Za-z0-9_]+\(.*\);$'
grep -hE "$pat" "${gen[@]}" | sort > "$out/generated"
grep -hE "$pat" tests/objects/objects.c | sort > "$out/declared"
if ! diff -u "$out/generated" "$out/declared"; then
  echo "objects: the prototypes in objects.c differ from the generated C" >&2
  exit 1
fi
echo "objects: $(wc -l < "$out/declared") prototypes agree with the generated C"
cc -std=c11 -O2 -fPIC -Wall -Werror -I "$prefix/include" -c tests/objects/objects.c -o "$out/objects.o"
"$cc" -o "$out/objects" "$out/objects.o" "$fnv" "$objs" "$arrs"
"$out/objects"
