#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Fixtures of docs/soundness.md §13 for the image check (§9.3), binding (§9.4) and the SHSTK note
# (§9.5). `lake run asm_extern_imagecheck` checks `app` and the shared library `Routines:shared`;
# the other cases relink `app` from the checked link's response file with one change, or change a
# copy of the checked image, or are C components linked against the shared library, and run the
# checker `asm_extern_imagecheck` on a request naming them. Each must be accepted, or rejected
# with the expected message. Run from this directory, after `lake build` in the repository root.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
use=.lake/build/ir/Caller/Use.c.o.export
# The incompatible→clean case leaves a caller object built with other options; if the script stops
# before it is cleaned, it is removed on exit, so that the next run starts from a clean build.
cleanup() {
  [ -e "$work/incompatible" ] && rm -f "$use"
  rm -rf "$work"
}
trap cleanup EXIT
check=../../.lake/build/bin/asm_extern_imagecheck
clang="$(lean --print-prefix)/bin/clang"
img=.lake/build/asm_extern/image
fail=0

lake build app Routines Caller
lake run asm_extern_imagecheck app Routines:shared
./$img/app/app

# `request NAME IMAGE [KEY=VALUE...]`: the checked request of `app`, for another image, with the
# fields KEY replaced by the JSON values VALUE. Writes `$work/NAME.json`.
request() {
  local name=$1 image=$2
  shift 2
  python3 -I - "$img/app/request.json" "$work/$name.json" "$name" "$image" "$work/$name.report" \
    "$@" <<'EOF'
import json, sys
src, dst, name, image, report, *kvs = sys.argv[1:]
r = json.load(open(src))
r.update(name=name, image=image, report=report)
for kv in kvs:
    k, v = kv.split("=", 1)
    r[k] = json.loads(v)
json.dump(r, open(dst, "w"))
EOF
}

# `relink NAME PREFIX FLAGS...`: relink `app` with the objects PREFIX (a string, possibly empty)
# ahead of the checked link's inputs, and FLAGS after them; write the request for it.
relink() {
  local name=$1 prefix=$2
  shift 2
  mkdir -p "$work/$name"
  sed "s|-Wl,-Map=[^\"]*|-Wl,-Map=$work/$name/link.map|" "$img/app/link.rsp" > "$work/$name/rsp"
  { printf '%s\n' "$prefix"; cat "$work/$name/rsp"; } > "$work/$name/link.rsp"
  "$clang" -o "$work/$name/app" "@$work/$name/link.rsp" "$@" \
    > "$work/$name/link.out" 2> "$work/$name/link.err" || return 1
  request "$name" "$work/$name/app" "map=\"$work/$name/link.map\"" \
    "linkerOutput=\"$work/$name/link.out\""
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

sym=asm_extern_Routines_inc
# The C fixtures are built without CET marking (some distributions' compilers default to
# `-fcf-protection`), so that each reaches the check it is about rather than the IBT rejection.
cflags="-O2 -fcf-protection=none"

# The checked request, unchanged, and the default image: not SHSTK-marked, since the caller
# objects are not (§9.5).
cp "$img/app/request.json" "$work/checked.json"
python3 -I -c "import json,sys; r=json.load(open(sys.argv[1])); r['report']=sys.argv[2]; \
json.dump(r, open(sys.argv[1], 'w'))" "$work/checked.json" "$work/checked.report"
accept checked "SHSTK-marked: no"
grep -q '"status": "image-checked"' "$img/app/image.json" || { echo "FAIL: app's record"; fail=1; }

# §9.3, constructed images: copies of the checked image with one change, checked with the map
# and linker output of the checked link.
python3 -I elfpatch.py flip "$img/app/app" "$work/flip" "$sym"
request flip "$work/flip"
reject flip "bytes of \`$sym\` differ from the checked object at offset 0"
python3 -I elfpatch.py reloc-to "$img/app/app" "$work/reloc-to" "$sym"
request reloc-to "$work/reloc-to"
reject reloc-to "the loader writes [S − 4, S + 4) with \`S\` = "
python3 -I elfpatch.py reloc-ty "$img/app/app" "$work/copy-reloc" 5
request copy-reloc "$work/copy-reloc"
reject copy-reloc "relocation type R_X86_64_COPY is not supported"
python3 -I elfpatch.py zero-load "$img/app/app" "$work/zero-load" "$sym"
request zero-load "$work/zero-load"
reject zero-load "\`$sym\` is mapped by more than one segment"
python3 -I elfpatch.py writable "$img/app/app" "$work/writable" "$sym"
request writable "$work/writable"
reject writable "\`$sym\` is in a segment that is not executable, or is writable"
python3 -I elfpatch.py sym-size "$img/app/app" "$work/sym-size" "$sym"
request sym-size "$work/sym-size"
reject sym-size "the size of \`$sym\` in \`sym-size\` is"
python3 -I elfpatch.py sym-addr "$img/app/app" "$work/sym-addr" "$sym"
request sym-addr "$work/sym-addr"
reject sym-addr "but the map placed its section at"
python3 -I elfpatch.py sym-type "$img/app/app" "$work/sym-type" "$sym"
request sym-type "$work/sym-type"
reject sym-type "\`$sym\` is not STT_FUNC in \`sym-type\`"
python3 -I elfpatch.py sym-bind "$img/app/app" "$work/sym-bind" "$sym"
request sym-bind "$work/sym-bind"
reject sym-bind "\`$sym\` is not bound locally in \`sym-bind\`"
python3 -I elfpatch.py dyn-tag "$img/app/app" "$work/textrel" 22
request textrel "$work/textrel"
reject textrel "DT_TEXTREL is not supported"
python3 -I elfpatch.py dyn-tag "$img/app/app" "$work/rel" 17
request rel "$work/rel"
reject rel "DT_REL relocations are not supported"

# §9.3 inputs: the records the check reads must be the ones of the checked link.
# `edit_request NAME PYTHON-STATEMENT`: the checked request of `app`, changed by the statement (on
# `r`, the request; `work` is the work directory).
edit_request() {
  python3 -I -c "import json,sys,shutil,os; r=json.load(open(sys.argv[1])); work=sys.argv[2]; $2; \
r['report']=work+'/'+sys.argv[3]+'.report'; json.dump(r, open(work+'/'+sys.argv[3]+'.json', 'w'))" \
    "$img/app/request.json" "$work" "$1"
}
edit_request agg-digest "r['aggregates'][0]['sha256'] = '0' * 64"
reject agg-digest "has changed since it was linked"
# A link map that neither places nor removes a routine of a linked aggregate.
grep -v "(.text.$sym)" "$img/app/link.map" > "$work/nomap.map"
request nomap "$img/app/app" "map=\"$work/nomap.map\""
reject nomap "the link map neither places nor removes \`.text.$sym\`"
# A reader record changed after the reader wrote it.
cp -r "$img/app/scan" "$work/scan"
printf ' ' >> "$work/scan/modules/Routines.Inc.json"
edit_request scan-record "r['scan'] = work + '/scan'"
reject scan-record "the reader's records of \`Routines.Inc\` do not have the digest its inventory lists"
# A library inventory whose routines are not the scan's.
lib_inv=$(python3 -I -c "import json,sys; r=json.load(open(sys.argv[1])); \
print([f for f in r['libraryInventories'] if '/Routines/' in f][0])" "$img/app/request.json")
python3 -I -c "import json,sys; r=json.load(open(sys.argv[1])); r['routines']=[]; \
json.dump(r, open(sys.argv[2], 'w'))" "$lib_inv" "$work/routines-inventory.json"
edit_request lib-inventory \
  "r['libraryInventories'] = [work + '/routines-inventory.json' if '/Routines/' in f else f for f in r['libraryInventories']]"
reject lib-inventory "the routines of \`Routines.Inc\` in its library's inventory are not those the reader found"
# A caller C file that declares the routine twice, or uses an unknown reserved symbol.
for case in twice unknown; do
  if [ $case = twice ]; then
    sed 's/^uint64_t asm_extern_Routines_inc(uint64_t);/&\n&/' .lake/build/ir/Caller/Use.c
  else
    sed 's/^uint64_t asm_extern_Routines_inc(uint64_t);/&\nuint64_t asm_extern_Routines_other(uint64_t);/' \
      .lake/build/ir/Caller/Use.c
  fi > "$work/Use-$case.c"
  edit_request "c-$case" "[c.update(c=work + '/Use-$case.c') for c in r['callers'] if c['c'].endswith('/Caller/Use.c')]"
done
reject c-twice "declares \`$sym\` more than once"
reject c-unknown "uses \`asm_extern_Routines_other\`, which is not a routine of"

# §9.3, relinked images.
relink relr "" -Wl,-z,pack-relative-relocs
reject relr "DT_RELR"
relink stripped "" -Wl,-s
reject stripped "has no symbol table and cannot be image-checked"
relink nopie "" -no-pie
accept nopie "ET_EXEC"
"$work/nopie/app" > /dev/null

# §9.3 provenance: another definition, or a reference from an object that is not a checked caller.
cc $cflags -c -o "$work/strong.o" consumers/other.c
cc $cflags -c -DWEAK -o "$work/weak.o" consumers/other.c
cc $cflags -c -fPIC -o "$work/plt.o" consumers/plt.c
if relink strong "\"$work/strong.o\""; then
  echo "FAIL: strong: a second strong definition linked"; fail=1
elif grep -qF "duplicate symbol: $sym" "$work/strong/link.err"; then
  echo "ok: strong (the link fails)"
else
  echo "FAIL: strong:"; cat "$work/strong/link.err"; fail=1
fi
relink weak "\"$work/weak.o\""
reject weak "\`$sym\` comes from \`$work/weak.o\` (definition), not from the checked object"
relink unchecked-caller "\"$work/plt.o\""
reject unchecked-caller "references \`$sym\`, but it is not a checked caller object"

# §9.3 caller prototypes: a C file whose prototype is not the reader's.
sed 's/^uint64_t asm_extern_Routines_inc(uint64_t);/uint32_t asm_extern_Routines_inc(uint32_t);/' \
  .lake/build/ir/Caller/Use.c > "$work/Use.c"
python3 -I -c "
import json, sys
r = json.load(open(sys.argv[1]))
for c in r['callers']:
    if c['c'].endswith('/Caller/Use.c'): c['c'] = sys.argv[2]
r['report'] = sys.argv[3]
json.dump(r, open(sys.argv[4], 'w'))" "$img/app/request.json" "$work/Use.c" \
  "$work/prototype.report" "$work/prototype.json"
reject prototype "declares \`uint32_t asm_extern_Routines_inc(uint32_t);\`, but the"

# §9.5: a link forced to SHSTK is accepted and marked; one forced to IBT is rejected.
relink shstk "" -Wl,-z,shstk
accept shstk "SHSTK-marked: yes"
relink ibt "" -Wl,-z,force-ibt
reject ibt "IBT-marked image"

# §9.4 binding. The shared library's routine is hidden: a consumer executable with its own
# definition of the symbol does not interpose on the library's internal call.
so=$img/Routines_shared
cc $cflags -o "$work/consumer" consumers/consumer.c -L "$so" -lasm__external__image__fixture_Routines \
  -Wl,-rpath,"$PWD/$so" -Wl,--allow-shlib-undefined
"$work/consumer"
echo "ok: consumer (the library's call runs the checked routine)"
# The consumer, and components that reach the library's routine by name, are not image-checked:
# the routine is not in them, and calls across shared libraries are not covered.
empty='aggregates=[] callers=[] libraryInventories=[] scan=null map=null linkerOutput=null'
request consumer "$work/consumer" $empty
reject consumer "has the symbol \`$sym\`, which is not a checked routine of the image"
for c in plt got; do
  cc $cflags -shared -fPIC -o "$work/lib$c.so" consumers/$c.c
  request "$c" "$work/lib$c.so" $empty
done
reject plt "references \`$sym\` from another component (a R_X86_64_JUMP_SLOT"
reject got "references \`$sym\` from another component (a R_X86_64_GLOB_DAT"

# §5.5 replay binding: the replay of `app` is bound to its image record, its inventory and the
# `.olean` files its reader run read.
lake run asm_extern_replay --image app > /dev/null
grep -qF '"status": "replay-checked"' "$img/app/replay.json" && echo "ok: replay --image app" ||
  { echo "FAIL: replay --image app"; fail=1; }
# `replay_rejects NAME MESSAGE CMD...`: CMD must fail, printing MESSAGE.
replay_rejects() {
  local name=$1 msg=$2 out
  shift 2
  if out=$("$@" 2>&1); then
    echo "FAIL: $name was accepted"; fail=1
  elif grep -qF -- "$msg" <<< "$out"; then
    echo "ok: $name"
  else
    echo "FAIL: $name (expected \`$msg\`):"; echo "$out" | tail -5; fail=1
  fi
}
# A checked image changed after the image check.
cp "$img/app/app" "$work/app.saved"
printf '\0' >> "$img/app/app"
replay_rejects replay-image "no longer has the digest its image record lists" \
  lake run asm_extern_replay --image app
cp "$work/app.saved" "$img/app/app"
# The replay executable, on an inventory changed by hand.
inv=$img/app/scan/inventory.json
replay=(lake env ../../.lake/build/bin/asm_extern_replay --sysroot "$(lean --print-prefix)"
  --base "$PWD/../../.lake/packages/Kraken/.lake/build/lib/lean"
  --base "$PWD/../../.lake/build/lib/lean")
"${replay[@]}" --inventory "$inv" Routines.Inc > /dev/null && echo "ok: replay Routines.Inc" ||
  { echo "FAIL: replay Routines.Inc"; fail=1; }
edit_inventory() { # OUT PYTHON-STATEMENT (on `r`, the inventory)
  python3 -I -c "import json,sys; r=json.load(open(sys.argv[1])); $2; \
json.dump(r, open(sys.argv[3], 'w'))" "$inv" "" "$1"
}
edit_inventory "$work/inv-nocert.json" \
  "r['routines'] = [x for x in r['routines'] if x['symbol'] != 'asm_extern_Routines_inc']"
replay_rejects replay-unlisted "\`Routines.inc._asm_verified\` of Routines.Inc is not a certificate of the inventory" \
  "${replay[@]}" --inventory "$work/inv-nocert.json" Routines.Inc
edit_inventory "$work/inv-hash.json" \
  "[x.update(typeHash='1') for x in r['routines'] if x['symbol'] == 'asm_extern_Routines_inc']"
replay_rejects replay-type-hash "the type of \`Routines.inc._asm_verified\` does not have the hash the inventory records" \
  "${replay[@]}" --inventory "$work/inv-hash.json" Routines.Inc
edit_inventory "$work/inv-unaudited.json" \
  "r['records'] = [x for x in r['records'] if x['module'] != ['Routines', 'Inc']]"
replay_rejects replay-unaudited "Routines.Inc is not a module that the inventory" \
  "${replay[@]}" --inventory "$work/inv-unaudited.json" Routines.Inc
edit_inventory "$work/inv-olean.json" \
  "[x.update(sha256='0' * 64) for x in r['imports'] if x['path'].endswith('/Routines/Inc.olean')]"
replay_rejects replay-olean "Routines/Inc.olean is not the file the reader read" \
  "${replay[@]}" --inventory "$work/inv-olean.json" Routines.Inc

# §13 fixture 4e: with the override check disabled, a prototype whose compiled code differs from
# its definition builds, and the difftest reports the mismatch (§12, check 6).
lake build difftest > /dev/null
if out=$(.lake/build/bin/difftest); then
  echo "FAIL: 4e: the difftest found no mismatch"; fail=1
elif grep -qF "mismatch: on 41, the routine \`asm_extern_Override_inc\` gives 42, but the compiled \
prototype \`Override.incImpl\` gives 43" <<< "$out"; then
  echo "ok: 4e"
else
  echo "FAIL: 4e:"; echo "$out"; fail=1
fi

# §13 incompatible→clean: a caller object built under an untraced option (left in `.lake` by an
# earlier build, which §1.1 includes) is detected; removing it and building again checks.
touch "$work/incompatible"
rm -f "$use"
lake build -R -K weak=1 +Caller.Use:o > /dev/null
lake build -R app > /dev/null
if out=$(lake run asm_extern_imagecheck app 2>&1); then
  echo "FAIL: incompatible: accepted"; fail=1
elif grep -qF "caller object \`Use.c.o.export\` does not match its checked recompilation" <<< "$out"
then
  echo "ok: incompatible"
else
  echo "FAIL: incompatible:"; echo "$out"; fail=1
fi
rm -f "$use" "$work/incompatible"
lake build app > /dev/null
lake run asm_extern_imagecheck app > /dev/null
./$img/app/app > /dev/null
echo "ok: clean"

exit $fail
