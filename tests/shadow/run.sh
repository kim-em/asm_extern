#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# The replay loads the pinned modules from explicit locations (the parts that the base file of
# `lake run asm_extern_replay` names): a copy of a pinned module earlier in `LEAN_PATH` must be
# rejected, not used as the base. One case per pinned package whose modules a fixture can copy:
# `AsmExtern` (this package) and `LeanObjectModel` (the pinned `lean_object_model`). Run after
# `lake build` and `lake run asm_extern_replay`, which writes the base file, the inventory and the
# reader request used here.
#
# The replay runs without `--parts`, so that it finds the target's imports through `LEAN_PATH`.
# That search path is not the build directories, which with Lake's artifact cache need not hold
# the `.olean` parts: it is a directory of symbolic links to the parts that the base file and the
# reader request name (Lake's build results, with the cache files of the cache), laid out as a
# build directory. With it alone the replay must pass; with a copy of a pinned module before it,
# the replay must fail on that module and on no other.
set -euo pipefail
cd "$(dirname "$0")/../.."
# Not in /tmp, which may be memory: the copies of the pinned modules are a few hundred MB.
out=$(mktemp -d /var/tmp/shadow.XXXXXX)
trap 'rm -rf "$out"' EXIT
sysroot="$(lean --print-prefix)"
base="$PWD/.lake/build/asm_extern/replay/base.json"
inv="$PWD/.lake/build/asm_extern/lib/AsmExternTests/inventory.json"
req="$PWD/.lake/build/asm_extern/lib/AsmExternTests/request.json"
exe="$PWD/.lake/build/bin/asm_extern_replay"
for f in "$base" "$inv" "$req" "$exe"; do
  [ -f "$f" ] || { echo "shadow: $f is missing; run lake run asm_extern_replay first" >&2; exit 1; }
done

# lay MODE DIR [MODULE]: lay out in DIR, as in a build directory, the parts of every module that
# the base file or the reader request names: with MODE `link` as symbolic links to them, with
# MODE `copy` as copies, of MODULE and its submodules only.
lay() {
  python3 -I - "$1" "$2" "${3:-}" "$base" "$req" <<'PY'
import json, os, shutil, sys
from pathlib import Path
mode, dest, mod, files = sys.argv[1], Path(sys.argv[2]), sys.argv[3], sys.argv[4:]
parts = {}
for f in files:
    for m in json.load(open(f))["modules"]:
        name = tuple(c if isinstance(c, str) else str(c["num"]) for c in m["module"])
        ps = {p["kind"]: p["path"] for p in m["parts"]}
        if parts.setdefault(name, ps) != ps:
            sys.exit(f"shadow: the module {'.'.join(name)} has different parts in {files}")
n = 0
for name, ps in parts.items():
    if mode == "copy" and name[0] != mod:
        continue
    for kind, path in ps.items():
        dst = dest.joinpath(*name).with_name(f"{name[-1]}.{kind}")
        dst.parent.mkdir(parents=True, exist_ok=True)
        if mode == "link":
            os.symlink(path, dst)
        else:
            shutil.copyfile(path, dst)
        n += 1
if n == 0:
    sys.exit(f"shadow: no parts to {mode} for {mod or 'the search path'}")
PY
}

replay() {
  LEAN_PATH=$1 "$exe" --sysroot "$sysroot" --base "$base" --inventory "$inv" AsmExternTests.Inc
}

lay link "$out/lib"
if ! replay "$out/lib" > "$out/control.log" 2>&1; then
  cat "$out/control.log"
  echo "shadow: the replay through the search path fails without a shadowed module" >&2
  exit 1
fi
echo "ok: without a shadowed module, the replay through the search path passes"

# case_ NAME MODULE: a copy of the parts of MODULE and of its submodules first in `LEAN_PATH` must
# be rejected, on those modules only.
case_() {
  local name=$1 mod=$2 shadow="$out/$1"
  lay copy "$shadow" "$mod"
  if replay "$shadow:$out/lib" > "$out/$name.log" 2>&1; then
    cat "$out/$name.log"
    echo "shadow: replay accepted a shadowed copy of the pinned module $mod" >&2
    exit 1
  fi
  # Without `-q`, so that the first `grep` is not cut off by a closed pipe (`pipefail`).
  if ! grep -F "imports \`$mod" "$out/$name.log" | grep -F "but the pinned module is" \
      > /dev/null; then
    cat "$out/$name.log"
    echo "shadow: the replay of a shadowed $mod failed, but not on the shadowed module" >&2
    exit 1
  fi
  if grep -F "but the pinned module is" "$out/$name.log" \
      | grep -vE "imports \`$mod(\\.[^\`]*)?\` from #\\[$shadow/" > /dev/null; then
    cat "$out/$name.log"
    echo "shadow: the replay of a shadowed $mod failed on a module that is not shadowed" >&2
    exit 1
  fi
  grep -m1 -F "imports \`$mod" "$out/$name.log"
  echo "ok: a shadowed copy of $mod is rejected"
}

case_ asmextern AsmExtern
case_ lean-object-model LeanObjectModel
