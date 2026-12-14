#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# The `USize` fixtures of docs/soundness.md §13 at the image level, on the checked test executable
# `asm_extern_demo` (run `lake run asm_extern_imagecheck asm_extern_demo` first, from the
# repository root). The checked request is accepted with the `USize` routines retained, and each
# caller's C prototype must be the reader's, with `size_t`: a caller C file that declares a `USize`
# routine with `uint64_t` (the same width, another C type) is rejected.
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
check=.lake/build/bin/asm_extern_imagecheck
demo=.lake/build/asm_extern/image/exe/asm_external/asm_extern_demo
xor=asm_extern_AsmExternalTests_USizeRoutines_usizeXor
fail=0

# `request NAME [PYTHON]`: the checked request, with its report in `$work`, edited by PYTHON (on
# `r`, with `work` bound). Writes `$work/NAME.json`.
request() {
  python3 -I - "$demo/request.json" "$work/$1.json" "$work" "${2:-}" <<'PY'
import json, sys
src, dst, work, edit = sys.argv[1:]
r = json.load(open(src))
r["report"] = work + "/" + dst.rsplit("/", 1)[1] + ".report"
exec(edit)
json.dump(r, open(dst, "w"))
PY
}
accept() { # NAME EXPECTED-OUTPUT
  local out
  if out=$("$check" "$work/$1.json" 2>&1) && grep -qF -- "$2" <<< "$out"; then
    echo "ok: $1"
  else
    echo "FAIL: $1 (expected acceptance with \`$2\`):"; echo "$out"; fail=1
  fi
}
reject() { # NAME EXPECTED-MESSAGE
  local out
  if out=$("$check" "$work/$1.json" 2>&1); then
    echo "FAIL: $1 was accepted:"; echo "$out"; fail=1
  elif grep -qF -- "$2" <<< "$out"; then
    echo "ok: $1"
  else
    echo "FAIL: $1 (expected \`$2\`):"; echo "$out"; fail=1
  fi
}

request checked
accept checked "\`asm_extern_demo\` is image-checked"
for s in "$xor" asm_extern_AsmExternalTests_USizeRoutines_usizeToUInt64 \
    asm_extern_AsmExternalTests_USizeRoutines_usizeZero asm_extern_AsmExternalTests_USizeRoutines_usizeAdd \
    asm_extern_AsmExternalTests_USizeRoutines_usizeMul; do
  if python3 -I -c "
import json, sys
r = json.load(open(sys.argv[1]))
assert any(x['symbol'] == sys.argv[2] and 'address' in x for x in r['routines']), r['routines']" \
      "$work/checked.json.report" "$s" 2> "$work/retained.err"; then
    echo "ok: $s is a retained routine of the checked image"
  else
    echo "FAIL: $s is not a retained routine of the checked image"; cat "$work/retained.err"; fail=1
  fi
done

# The caller `AsmExternalTests.Main` with the `USize` routine declared over `uint64_t`.
main_c=.lake/build/ir/AsmExternalTests/Main.c
grep -qxF "size_t $xor(size_t, size_t);" "$main_c" ||
  { echo "FAIL: $main_c does not declare \`size_t $xor(size_t, size_t);\`"; exit 1; }
sed "s/^size_t $xor(size_t, size_t);\$/uint64_t $xor(uint64_t, uint64_t);/" "$main_c" \
  > "$work/Main.c"
request uint64 "[c.update(c=work + '/Main.c') for c in r['callers'] if c['module'] == ['AsmExternalTests', 'Main']]"
reject uint64 "declares \`uint64_t $xor(uint64_t, uint64_t);\`, but the final signature of \`AsmExternalTests.USizeRoutines.usizeXor\` gives \`size_t $xor(size_t, size_t);\`"

exit $fail
