#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Fixtures for the image check, binding and the SHSTK note. `lake run asm_extern_imagecheck` checks
# `app` and the shared library `Routines:shared`; the other cases relink `app` from the checked
# link's response file with one change, or change a copy of the checked image, or are C components
# linked against the shared library, and run the checker `asm_extern_imagecheck` on a request naming
# them. Each must be accepted, or rejected with the expected message. Run from this directory; the
# checker and the replay executable are built by the `lake run asm_extern_imagecheck` and
# `lake run asm_extern_replay` steps below.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
use=.lake/build/ir/Caller/Use.c.o.export
# The incompatible→clean case leaves a caller object built with other options; if the script stops
# before it is cleaned, it is removed on exit, so that the next run starts from a clean build.
# Cases that change a build output in place save it first (`save`); it is restored on exit too.
# The checks of `accept` and `reject` run in the background (see below); `save` and `restore`
# first wait for those started so far (`settle`), so that each check sees the files as they were
# when it was started.
saved=()
save() { settle; cp "$1" "$work/saved.${#saved[@]}"; saved+=("$1"); }
restore() {
  local i
  settle
  for i in "${!saved[@]}"; do cp "$work/saved.$i" "${saved[$i]}"; done
  saved=()
}
cleanup() {
  kill $(jobs -p) 2> /dev/null || true
  wait 2> /dev/null || true
  checks=()
  [ -e "$work/incompatible" ] && rm -f "$use"
  restore
  rm -rf "$work"
}
trap cleanup EXIT
check=../../.lake/build/bin/asm_extern_imagecheck
clang="$(lean --print-prefix)/bin/clang"
img=.lake/build/asm_extern/image
# The checked images: `image/<kind>/<package>/<name>`.
app=$img/exe/asm_extern_image_fixture/app
fail=0
here=$(pwd -P)

lake build app Routines Caller staleapp Routines_shared
lake run asm_extern_imagecheck app Routines:shared Routines_shared staleapp
./$app/elf/app

# `request NAME IMAGE [KEY=VALUE...]`: the checked request of `app`, for another image, with the
# fields KEY replaced by the JSON values VALUE. Writes `$work/NAME.json`.
request() {
  local name=$1 image=$2
  shift 2
  python3 -I - "$app/request.json" "$work/$name.json" "$name" "$image" "$work/$name.report" \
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
  sed "s|-Wl,-Map=[^\"]*|-Wl,-Map=$work/$name/link.map|" "$app/link.rsp" > "$work/$name/rsp"
  { printf '%s\n' "$prefix"; cat "$work/$name/rsp"; } > "$work/$name/link.rsp"
  "$clang" -o "$work/$name/app" "@$work/$name/link.rsp" "$@" \
    > "$work/$name/link.out" 2> "$work/$name/link.err" || return 1
  request "$name" "$work/$name/app" "map=\"$work/$name/link.map\"" \
    "linkerOutput=\"$work/$name/link.out\""
}

# `accept NAME EXPECTED-OUTPUT` and `reject NAME EXPECTED-MESSAGE` start the checker on the request
# `$work/NAME.json` in the background, at most `nproc` at a time (`start_check` starts any command
# so); `settle` waits for every check started so far and prints, in the order they were started,
# whether each was accepted with its expected output, or rejected with its expected message.
checks=()
started=0
start_check() { # accept|reject NAME EXPECTED CMD...
  while [ "$(jobs -rp | wc -l)" -ge "$(nproc)" ]; do wait -n || true; done
  local k=$started
  started=$((k + 1))
  checks+=("$k" "$1" "$2" "$3")
  shift 3
  ( code=0; "$@" > "$work/check.$k.out" 2>&1 || code=$?
    echo "$code" > "$work/check.$k.code" ) &
}
accept() { start_check accept "$1" "$2" "$check" "$work/$1.json"; }
reject() { start_check reject "$1" "$2" "$check" "$work/$1.json"; }
settle() {
  wait
  local i k kind name want out code
  for ((i = 0; i < ${#checks[@]}; i += 4)); do
    k=${checks[i]} kind=${checks[i + 1]} name=${checks[i + 2]} want=${checks[i + 3]}
    out=$(cat "$work/check.$k.out")
    code=$(cat "$work/check.$k.code" 2> /dev/null || echo "not run")
    if [ "$kind" = accept ]; then
      if [ "$code" = 0 ] && grep -qF -- "$want" <<< "$out"; then
        echo "ok: $name"
      else
        echo "FAIL: $name (expected acceptance with \`$want\`):"; echo "$out"; fail=1
      fi
    elif [ "$code" = 0 ]; then
      echo "FAIL: $name was accepted:"; echo "$out"; fail=1
    elif [ "$code" != "not run" ] && grep -qF -- "$want" <<< "$out"; then
      echo "ok: $name"
    else
      echo "FAIL: $name (expected \`$want\`):"; echo "$out"; fail=1
    fi
  done
  checks=()
}

sym=asm_extern_Routines_inc
# The C fixtures are built without CET marking (some distributions' compilers default to
# `-fcf-protection`), so that each reaches the check it is about rather than the IBT rejection.
cflags="-O2 -fcf-protection=none"

# The checked request, unchanged, and the default image: not SHSTK-marked, since the caller
# objects are not.
cp "$app/request.json" "$work/checked.json"
python3 -I -c "import json,sys; r=json.load(open(sys.argv[1])); r['report']=sys.argv[2]; \
json.dump(r, open(sys.argv[1], 'w'))" "$work/checked.json" "$work/checked.report"
accept checked "SHSTK-marked: no"
grep -q '"status": "image-checked"' "$app/image.json" || { echo "FAIL: app's record"; fail=1; }

# Constructed images: copies of the checked image with one change, checked with the map
# and linker output of the checked link.
python3 -I elfpatch.py flip "$app/elf/app" "$work/flip" "$sym"
request flip "$work/flip"
reject flip "bytes of \`$sym\` differ from the checked object at offset 0"
python3 -I elfpatch.py reloc-to "$app/elf/app" "$work/reloc-to" "$sym"
request reloc-to "$work/reloc-to"
reject reloc-to "the loader writes [S − 4, S + 4) with \`S\` = "
python3 -I elfpatch.py reloc-ty "$app/elf/app" "$work/copy-reloc" 5
request copy-reloc "$work/copy-reloc"
reject copy-reloc "relocation type R_X86_64_COPY is not supported"
python3 -I elfpatch.py zero-load "$app/elf/app" "$work/zero-load" "$sym"
request zero-load "$work/zero-load"
reject zero-load "\`$sym\` is mapped by more than one segment"
python3 -I elfpatch.py writable "$app/elf/app" "$work/writable" "$sym"
request writable "$work/writable"
reject writable "\`$sym\` is in a segment that is not readable and executable, or is writable"
python3 -I elfpatch.py sym-size "$app/elf/app" "$work/sym-size" "$sym"
request sym-size "$work/sym-size"
reject sym-size "the size of \`$sym\` in \`sym-size\` is"
python3 -I elfpatch.py sym-addr "$app/elf/app" "$work/sym-addr" "$sym"
request sym-addr "$work/sym-addr"
reject sym-addr "but the map placed its section at"
python3 -I elfpatch.py sym-to "$app/elf/app" "$work/flag-symtab" main:asm_extern__cpu_bmi2
request flag-symtab "$work/flag-symtab"
reject flag-symtab "has the symbol \`main\` at"
# The same image with a map that agrees with it: the routine is not 16-byte aligned.
python3 -I - "$app/link.map" "$work/sym-addr-map" "$sym" <<'EOF'
import sys
src, dst, sym = sys.argv[1:]
out = []
for line in open(src).read().split("\n"):
    if f":(.text.{sym})" in line:
        vma = line.split()[0]
        line = line.replace(vma, format(int(vma, 16) + 1, "x").rjust(len(vma)), 1)
    out.append(line)
open(dst, "w").write("\n".join(out))
EOF
request sym-misaligned "$work/sym-addr" "map=\"$work/sym-addr-map\""
reject sym-misaligned "which is not a multiple of 16, the alignment of its section"
python3 -I elfpatch.py sym-type "$app/elf/app" "$work/sym-type" "$sym"
request sym-type "$work/sym-type"
reject sym-type "\`$sym\` is not STT_FUNC in \`sym-type\`"
python3 -I elfpatch.py sym-bind "$app/elf/app" "$work/sym-bind" "$sym"
request sym-bind "$work/sym-bind"
reject sym-bind "\`$sym\` is not bound locally in \`sym-bind\`"
python3 -I elfpatch.py dyn-tag "$app/elf/app" "$work/textrel" 22
request textrel "$work/textrel"
reject textrel "DT_TEXTREL is not supported"
python3 -I elfpatch.py dyn-tag "$app/elf/app" "$work/rel" 17
request rel "$work/rel"
reject rel "DT_REL relocations are not supported"
python3 -I elfpatch.py dyn-set "$app/elf/app" "$work/df-textrel" 30=4
request df-textrel "$work/df-textrel"
reject df-textrel "DT_TEXTREL is not supported"
python3 -I elfpatch.py dyn-set "$app/elf/app" "$work/pltrel" 20=17
request pltrel "$work/pltrel"
reject pltrel "DT_PLTREL is not DT_RELA"
python3 -I elfpatch.py dyn-set "$app/elf/app" "$work/relaent" 9=16
request relaent "$work/relaent"
reject relaent "DT_RELAENT is not 24"
python3 -I elfpatch.py short-file "$app/elf/app" "$work/short-file" "$sym"
request short-file "$work/short-file"
reject short-file "\`$sym\` is not inside the file-backed part of exactly one PT_LOAD segment"
python3 -I elfpatch.py dyn-def "$app/elf/app" "$work/dyn-def" "$sym"
request dyn-def "$work/dyn-def"
reject dyn-def "\`.dynsym\` of \`dyn-def\` has an entry for \`$sym\`"
python3 -I elfpatch.py dyn-undef "$app/elf/app" "$work/dyn-undef" "$sym"
request dyn-undef "$work/dyn-undef"
reject dyn-undef "\`dyn-undef\` references \`$sym\` from another component; calls across"
# A second strong definition, which the linker refuses (below), checked at the checker too.
python3 -I elfpatch.py sym-dup "$app/elf/app" "$work/sym-dup" "$sym"
request sym-dup "$work/sym-dup"
reject sym-dup "\`.symtab\` of \`sym-dup\` has 2 definitions of \`$sym\`, not one"

# Inputs: the records the check reads must be the ones of the checked link.
# `edit_request NAME PYTHON-STATEMENT`: the checked request of `app`, changed by the statement (on
# `r`, the request; `work` is the work directory).
edit_request() {
  python3 -I -c "import json,sys,shutil,os; r=json.load(open(sys.argv[1])); work=sys.argv[2]; $2; \
r['report']=work+'/'+sys.argv[3]+'.report'; json.dump(r, open(work+'/'+sys.argv[3]+'.json', 'w'))" \
    "$app/request.json" "$work" "$1"
}
edit_request agg-digest "r['aggregates'][0]['sha256'] = '0' * 64"
reject agg-digest "has changed since it was linked"
# A link map that neither places nor removes a routine of a linked aggregate.
grep -v "(.text.$sym)" "$app/link.map" > "$work/nomap.map"
request nomap "$app/elf/app" "map=\"$work/nomap.map\""
reject nomap "the link map neither places nor removes \`.text.$sym\`"
# A reader record changed after the reader wrote it.
cp -r "$app/scan" "$work/scan"
printf ' ' >> "$work/scan/modules/Routines.Inc.json"
edit_request scan-record "r['scan'] = work + '/scan'"
reject scan-record "the reader's records of \`Routines.Inc\` do not have the digest its inventory lists"
# The aggregate's binding: the reader record, library inventory, member record and evidence
# it was checked against. `edit_json FILE PYTHON-STATEMENT` changes FILE in place (on `r`); `sha
# FILE` is its digest.
edit_json() {
  python3 -I -c "import json,sys; r=json.load(open(sys.argv[1])); $2; \
json.dump(r, open(sys.argv[1], 'w'))" "$1"
}
sha() { sha256sum "$1" | cut -d' ' -f1; }
agg_dir=.lake/build/asm_extern/Routines.Inc
lib_inv=.lake/build/asm_extern/lib/Routines/inventory.json
request binding "$app/elf/app"
# The binding's inventory is not one of the image's library inventories.
cp "$lib_inv" "$work/routines-inventory.json"
edit_request inv-other \
  "r['libraryInventories'] = [work + '/routines-inventory.json' if '/Routines/' in f else f for f in r['libraryInventories']]"
reject inv-other "was checked against the inventory $here/$lib_inv, which is not a library inventory of this image"
# The inventory changed after the aggregate was checked against it.
save "$lib_inv"
printf ' ' >> "$lib_inv"
reject binding "the library inventory $here/$lib_inv is not the one the aggregate of \`Routines.Inc\` was checked against"
restore
# An inventory (with the binding's digest) that lists other records of the module, or other
# routines, than the binding and the reader.
for case in inv-records inv-routines; do
  save "$lib_inv"; save "$agg_dir/binding.json"
  if [ $case = inv-records ]; then
    edit_json "$lib_inv" "[x.update(sha256='0' * 64) for x in r['records'] if x['module'] == ['Routines', 'Inc']]"
  else
    edit_json "$lib_inv" "r['routines'] = [x for x in r['routines'] if x['module'] != ['Routines', 'Inc']]"
  fi
  edit_json "$agg_dir/binding.json" "r['inventory']['sha256'] = '$(sha "$lib_inv")'"
  if [ $case = inv-records ]; then
    reject binding "the library inventory $here/$lib_inv lists other records of \`Routines.Inc\` than the aggregate's binding"
  else
    reject binding "the routines of \`Routines.Inc\` in its library's inventory are not those the reader found"
  fi
  restore
done
# The image's reader run gives other records of the module than the aggregate was checked
# against: the aggregate is not the current build's (as when an earlier build left it).
cp -r "$app/scan" "$work/scan-other"
printf ' ' >> "$work/scan-other/modules/Routines.Inc.json"
edit_json "$work/scan-other/inventory.json" \
  "[x.update(sha256='$(sha "$work/scan-other/modules/Routines.Inc.json")') for x in r['records'] if x['module'] == ['Routines', 'Inc']]"
edit_request records-other "r['scan'] = work + '/scan-other'"
reject records-other "was checked against other records of \`Routines.Inc\`"
# The member record or the evidence changed after the aggregate was built.
save "$agg_dir/members.json"
printf ' ' >> "$agg_dir/members.json"
reject binding "the member record of \`$here/$agg_dir/asm_extern.o\` is not the one its binding records"
restore
save "$agg_dir/$sym.evidence.json"
printf ' ' >> "$agg_dir/$sym.evidence.json"
reject binding "the evidence of \`$sym\` is not the one the binding of \`$here/$agg_dir/asm_extern.o\` records"
restore
# Every routine of a linked module is in the report. The reader's run on the image's modules
# lists one more module, `Ghost.Mod`, with a routine that has no aggregate, no section, no symbol
# and no reference in the image (as for a library whose native facets omit everything): it must
# not drop out of the report.
cp -r "$app/scan" "$work/scan-ghost"
python3 -I - "$work/scan-ghost" <<'PY'
import hashlib, json, sys
d = sys.argv[1]
rec = json.load(open(d + "/modules/Routines.Inc.json"))
rec["module"] = ["Ghost", "Mod"]
for r in rec["routines"]:
    r.update(symbol="asm_extern_Ghost_Mod_inc", decl=["Ghost", "inc"],
             certificate=["Ghost", "inc", "_asm_verified"],
             cPrototype="uint64_t asm_extern_Ghost_Mod_inc(uint64_t);")
    r["expected"]["symbol"] = "asm_extern_Ghost_Mod_inc"
json.dump(rec, open(d + "/modules/Ghost.Mod.json", "w"))
inv = json.load(open(d + "/inventory.json"))
inv["records"].append({"module": ["Ghost", "Mod"],
    "sha256": hashlib.sha256(open(d + "/modules/Ghost.Mod.json", "rb").read()).hexdigest()})
inv["routines"] += [dict(x, symbol="asm_extern_Ghost_Mod_inc", module=["Ghost", "Mod"],
                         decl=["Ghost", "inc"], certificate=["Ghost", "inc", "_asm_verified"])
                    for x in inv["routines"] if x["symbol"] == "asm_extern_Routines_inc"]
json.dump(inv, open(d + "/inventory.json", "w"))
PY
edit_request ghost "r['scan'] = work + '/scan-ghost'"
reject ghost "\`asm_extern_Ghost_Mod_inc\` is a routine of \`Ghost.Mod\`, which is linked into \`app\`, but the \`asm_extern.o\` aggregate of \`Ghost.Mod\` is not"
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
# A checked caller object that the linker reports as referencing the routine, whose C file does
# not mention it; and a C file that uses the routine without declaring its prototype.
grep -v "asm_extern_Routines_inc" .lake/build/ir/Caller/Use.c > "$work/Use-none.c"
edit_request c-none "[c.update(c=work + '/Use-none.c') for c in r['callers'] if c['c'].endswith('/Caller/Use.c')]"
reject c-none "Use.c.o.export\` references \`$sym\`, but its C file \`$work/Use-none.c\` does not declare it"
grep -v "^uint64_t asm_extern_Routines_inc(uint64_t);" .lake/build/ir/Caller/Use.c > "$work/Use-noproto.c"
edit_request c-noproto "[c.update(c=work + '/Use-noproto.c') for c in r['callers'] if c['c'].endswith('/Caller/Use.c')]"
reject c-noproto "uses \`$sym\` without its prototype"
# A linker trace without the routine's definition.
grep -v "definition of $sym\$" "$app/link.out" > "$work/nodef.out"
request nodef "$app/elf/app" "linkerOutput=\"$work/nodef.out\""
reject nodef "the linker's symbol trace has 0 definitions of \`$sym\`, not one"

# Relinked images.
relink relr "" -Wl,-z,pack-relative-relocs
reject relr "DT_RELR"
relink stripped "" -Wl,-s
reject stripped "has no symbol table and cannot be image-checked"
# An alias of a flag from `--defsym`, which the symbol trace shows as a reference from
# `<internal>` (`flag-symtab` above has one in `.symtab` alone, which the trace does not show).
relink flag-alias "" -Wl,--defsym=flag_alias=asm_extern__cpu_bmi2
reject flag-alias "\`<internal>\` references the flag \`asm_extern__cpu_bmi2\`"
relink nopie "" -no-pie
accept nopie "ET_EXEC"
"$work/nopie/app" > /dev/null

# Provenance: another definition, or a reference from an object that is not a checked caller.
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

# Link inputs, by their symbol tables: a C object with a weak definition of the routine and a
# call to it, linked after the facet object, directly or as an archive member; and a caller object
# whose C file reaches the routine through a `weakref` alias spelled in two string literals.
cc $cflags -c -fPIC -o "$work/weakstub.o" consumers/weakstub.c
relink weakstub "" "$work/weakstub.o"
reject weakstub "the link input $work/weakstub.o has the symbol \`$sym\` (defined, weak), but it is neither a checked aggregate nor a checked caller object"
mkdir -p "$work/ar"
cp "$work/weakstub.o" "$work/ar/weakstub.o"
"$(lean --print-prefix)/bin/llvm-ar" rcs "$work/ar/libweakstub.a" "$work/ar/weakstub.o"
relink weakstub-ar "" -Wl,-u,weak_helper "$work/ar/libweakstub.a"
reject weakstub-ar "the link input $work/ar/libweakstub.a(weakstub.o) has the symbol \`$sym\` (defined, weak), but it is neither"
{ cat .lake/build/ir/App.c
  printf '%s\n' 'static uint64_t E(uint64_t) __attribute__((weakref("as" "m_extern_Routines_inc")));' \
    'uint64_t evil_call(uint64_t a) { return E(a); }'; } > "$work/App-weakref.c"
"$(lean --print-prefix)/bin/leanc" -c -o "$work/App-weakref.o" "$work/App-weakref.c" -DLEAN_EXPORTING
app_o=$(python3 -I -c "import json,sys; r=json.load(open(sys.argv[1])); \
print([c['object'] for c in r['callers'] if c['module'] == ['App']][0])" "$app/request.json")
mkdir -p "$work/weakref"
sed "s|-Wl,-Map=[^\"]*|-Wl,-Map=$work/weakref/link.map|; s|\"$app_o\"|\"$work/App-weakref.o\"|" \
  "$app/link.rsp" > "$work/weakref/link.rsp"
"$clang" -o "$work/weakref/app" "@$work/weakref/link.rsp" -Wl,-u,evil_call > "$work/weakref/link.out"
edit_request weakref "r.update(name='weakref', image=work + '/weakref/app', map=work + '/weakref/link.map', linkerOutput=work + '/weakref/link.out'); [c.update(object=work + '/App-weakref.o', c=work + '/App-weakref.c') for c in r['callers'] if c['module'] == ['App']]"
reject weakref "\`$work/App-weakref.o\` references \`$sym\`, but its C file \`$work/App-weakref.c\` does not declare it"
# The same, with the symbol trace's line for it removed: the caller's symbol table is checked
# without the trace.
grep -v "^$work/App-weakref.o: reference to $sym\$" "$work/weakref/link.out" > "$work/weakref/notrace.out"
edit_request weakref-symtab "r.update(name='weakref', image=work + '/weakref/app', map=work + '/weakref/link.map', linkerOutput=work + '/weakref/notrace.out'); [c.update(object=work + '/App-weakref.o', c=work + '/App-weakref.c') for c in r['callers'] if c['module'] == ['App']]"
reject weakref-symtab "the caller object $work/App-weakref.o has the symbol \`$sym\` (undefined, weak): a caller may only reference a routine, by a global undefined symbol"

# Caller prototypes: a C file whose prototype is not the reader's.
sed 's/^uint64_t asm_extern_Routines_inc(uint64_t);/uint32_t asm_extern_Routines_inc(uint32_t);/' \
  .lake/build/ir/Caller/Use.c > "$work/Use.c"
python3 -I -c "
import json, sys
r = json.load(open(sys.argv[1]))
for c in r['callers']:
    if c['c'].endswith('/Caller/Use.c'): c['c'] = sys.argv[2]
r['report'] = sys.argv[3]
json.dump(r, open(sys.argv[4], 'w'))" "$app/request.json" "$work/Use.c" \
  "$work/prototype.report" "$work/prototype.json"
reject prototype "declares \`uint32_t asm_extern_Routines_inc(uint32_t);\`, but the"

# CET: a link forced to SHSTK is accepted and marked; one forced to IBT is rejected.
relink shstk "" -Wl,-z,shstk
accept shstk "SHSTK-marked: yes"
relink ibt "" -Wl,-z,force-ibt
reject ibt "IBT-marked image"

# Binding. The shared library's routine is hidden: a consumer executable with its own
# definition of the symbol does not interpose on the library's internal call.
so=$img/shared/asm_extern_image_fixture/Routines
cc $cflags -o "$work/consumer" consumers/consumer.c -L "$so/elf" -lasm__extern__image__fixture_Routines \
  -Wl,-rpath,"$PWD/$so/elf" -Wl,--allow-shlib-undefined
"$work/consumer"
echo "ok: consumer (the library's call runs the checked routine)"
# The consumer, and components that reach the library's routine by name, are not image-checked:
# the routine is not in them, and calls across shared libraries are not covered.
empty='aggregates=[] callers=[] libraryInventories=[] scan=null map=null linkerOutput=null flags=null'
request consumer "$work/consumer" $empty
reject consumer "has the symbol \`$sym\`, which is not a checked routine of the image"
for c in plt got; do
  cc $cflags -shared -fPIC -o "$work/lib$c.so" consumers/$c.c
  request "$c" "$work/lib$c.so" $empty
done
reject plt "references \`$sym\` from another component (a R_X86_64_JUMP_SLOT"
reject got "references \`$sym\` from another component (a R_X86_64_GLOB_DAT"

# Every check started above has finished before the replay and the builds below change the build
# outputs that they read.
settle

# Replay binding: the replay of `app` is bound to its image record, its inventory and the
# `.olean` files its reader run read.
lake run asm_extern_replay --image app > /dev/null
grep -qF '"status": "replay-checked"' "$app/replay.json" && echo "ok: replay --image app" ||
  { echo "FAIL: replay --image app"; fail=1; }
# The replay record binds every digest it lists: the image, the image record, the inventory and
# each module's replay record.
if python3 -I - "$app/replay.json" <<'PY'
import hashlib, json, sys
r = json.load(open(sys.argv[1]))
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
assert r["status"] == "replay-checked"
assert r["target"] == {"kind": "exe", "package": "asm_extern_image_fixture", "name": "app"}
img = json.load(open(r["imageRecord"]["path"]))
assert img["toolchain"] == r["toolchain"] and r["toolchain"]["githash"], r["toolchain"]
assert sha(r["image"]) == r["sha256"]
for k in ("imageRecord", "inventory"):
    assert sha(r[k]["path"]) == r[k]["sha256"], k
assert {".".join(m["module"]) if isinstance(m["module"], list) else m["module"]
        for m in r["modules"]} == {"AsmExternTests.Inc", "Routines.Inc"}, r["modules"]
for m in r["modules"]:
    assert sha(m["record"]) == m["sha256"], m
    rec = json.load(open(m["record"]))
    assert rec["schema"] == "asm_extern.replay" and rec["inventory"] == r["inventory"], m
PY
then echo "ok: replay record digests"; else echo "FAIL: replay record digests"; fail=1; fi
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
cp "$app/elf/app" "$work/app.saved"
printf '\0' >> "$app/elf/app"
replay_rejects replay-image "no longer has the digest its image record lists" \
  lake run asm_extern_replay --image app
cp "$work/app.saved" "$app/elf/app"
# The replay executable, on an inventory changed by hand, with the base file (the parts of the
# pinned modules) that `lake run asm_extern_replay --image app` above wrote.
inv=$app/scan/inventory.json
base=$PWD/.lake/build/asm_extern/replay/base.json
if [ ! -f "$base" ]; then echo "FAIL: no replay base file $base"; fail=1; fi
replay=(lake env ../../.lake/build/bin/asm_extern_replay --sysroot "$(lean --print-prefix)"
  --base "$base")
# These replays only read the inventories, so they run in the background (`start_check`), and the
# `save` below waits for them.
start_check accept "replay Routines.Inc" "" "${replay[@]}" --inventory "$inv" Routines.Inc
edit_inventory() { # OUT PYTHON-STATEMENT (on `r`, the inventory)
  python3 -I -c "import json,sys; r=json.load(open(sys.argv[1])); $2; \
json.dump(r, open(sys.argv[3], 'w'))" "$inv" "" "$1"
}
edit_inventory "$work/inv-nocert.json" \
  "r['routines'] = [x for x in r['routines'] if x['symbol'] != 'asm_extern_Routines_inc']"
start_check reject replay-unlisted "\`Routines.inc._asm_verified\` of Routines.Inc is not a certificate of the inventory" \
  "${replay[@]}" --inventory "$work/inv-nocert.json" Routines.Inc
edit_inventory "$work/inv-hash.json" \
  "[x.update(typeHash='1') for x in r['routines'] if x['symbol'] == 'asm_extern_Routines_inc']"
start_check reject replay-type-hash "the type of \`Routines.inc._asm_verified\` does not have the hash the inventory records" \
  "${replay[@]}" --inventory "$work/inv-hash.json" Routines.Inc
edit_inventory "$work/inv-unaudited.json" \
  "r['records'] = [x for x in r['records'] if x['module'] != ['Routines', 'Inc']]"
start_check reject replay-unaudited "Routines.Inc is not a module that the inventory" \
  "${replay[@]}" --inventory "$work/inv-unaudited.json" Routines.Inc
edit_inventory "$work/inv-olean.json" \
  "[x.update(sha256='0' * 64) for x in r['imports'] if x['path'].endswith('/Routines/Inc.olean')]"
start_check reject replay-olean "Routines/Inc.olean is not the file the reader read" \
  "${replay[@]}" --inventory "$work/inv-olean.json" Routines.Inc

# The replay wrapper (`--image`): the image record's inventory, and its routine set, are checked
# before any module is replayed; a transitive `.olean` the reader read is checked by the replay.
save "$inv"
printf ' ' >> "$inv"
replay_rejects replay-inventory "the inventory $here/$inv no longer has the digest the image record lists" \
  lake run asm_extern_replay --image app
restore
save "$app/image.json"
edit_json "$app/image.json" "r['discarded'] = []"
replay_rejects replay-routines "the routines of the image record are not those of its inventory" \
  lake run asm_extern_replay --image app
restore
save "$inv"; save "$app/image.json"
edit_json "$inv" "[x.update(sha256='0' * 64) for x in r['imports'] if x['path'].endswith('/Kraken/Attribute.olean')]"
edit_json "$app/image.json" "r['link']['scanInventorySha256'] = '$(sha "$inv")'"
replay_rejects replay-transitive "Kraken/Attribute.olean is not the file the reader read" \
  lake run asm_extern_replay --image app
restore
# The failed replay changed no record: the replay record's digests still hold, and nothing staged
# is left.
if python3 -I - "$app/replay.json" <<'PY'
import hashlib, json, sys
r = json.load(open(sys.argv[1]))
for m in r["modules"]:
    assert hashlib.sha256(open(m["record"], "rb").read()).hexdigest() == m["sha256"], m
PY
then
  if ls "$app/replay/"*.staged > /dev/null 2>&1; then
    echo "FAIL: replay-staged: staged records left"; fail=1
  else echo "ok: replay-staged"; fi
else echo "FAIL: replay-staged: a failed replay changed a record"; fail=1; fi

# Target identity: the shared library `Routines:shared` and the executable
# `Routines_shared` have separate records, each naming its target, and a replay refuses the
# record of another target.
shared=$img/shared/asm_extern_image_fixture/Routines
named=$img/exe/asm_extern_image_fixture/Routines_shared
python3 -I -c "
import json, sys
a, b = (json.load(open(f + '/image.json'))['target'] for f in sys.argv[1:])
assert a == {'kind': 'shared', 'package': 'asm_extern_image_fixture', 'name': 'Routines'}, a
assert b == {'kind': 'exe', 'package': 'asm_extern_image_fixture', 'name': 'Routines_shared'}, b
" "$shared" "$named" && echo "ok: target records" || { echo "FAIL: target records"; fail=1; }
lake run asm_extern_replay --image Routines:shared Routines_shared > /dev/null
python3 -I -c "
import hashlib, json, sys
r = json.load(open(sys.argv[1] + '/replay.json'))
assert r['target']['kind'] == 'shared' and r['image'].endswith('.so'), r
assert hashlib.sha256(open(r['image'], 'rb').read()).hexdigest() == r['sha256']
" "$shared" && echo "ok: replay --image Routines:shared" ||
  { echo "FAIL: replay --image Routines:shared"; fail=1; }
save "$shared/image.json"
cp "$named/image.json" "$shared/image.json"
replay_rejects replay-other-target "it is the record of another target" \
  lake run asm_extern_replay --image Routines:shared
restore

# Image directory: executables named `image.json` and `replay.json` (their `exeName`). The
# image is in `elf/`, so neither the image record nor the replay record overwrites it.
lake build recname replayname > /dev/null
lake run asm_extern_imagecheck recname replayname > /dev/null
lake run asm_extern_replay --image recname replayname > /dev/null
if python3 -I - "$img/exe/asm_extern_image_fixture" <<'PY'
import hashlib, json, sys
for target, file in (("recname", "image.json"), ("replayname", "replay.json")):
    d = sys.argv[1] + "/" + target
    img = json.load(open(d + "/image.json"))
    rep = json.load(open(d + "/replay.json"))
    assert img["status"] == "image-checked" and rep["status"] == "replay-checked", target
    elf = open(d + "/elf/" + file, "rb").read()
    assert elf[:4] == b"\x7fELF", target
    assert img["image"].endswith("/" + target + "/elf/" + file), img["image"]
    assert hashlib.sha256(elf).hexdigest() == img["sha256"] == rep["sha256"], target
PY
then echo "ok: exeName image.json, replay.json"; else echo "FAIL: exeName image.json, replay.json"; fail=1; fi

# Link inputs of a shared library: `moreLinkLibs` is rejected, as for an executable.
replay_rejects linked-shared "\`Linked:shared\` links \`moreLinkLibs\` or extern libraries, which are not supported" \
  lake run asm_extern_imagecheck Linked:shared

# The replay requires the image check's toolchain.
save "$app/image.json"
edit_json "$app/image.json" "r['toolchain']['githash'] = '0' * 40"
replay_rejects replay-toolchain "it was checked with another toolchain" \
  lake run asm_extern_replay --image app
restore

# Link inputs: an aggregate left in `.lake` by an earlier build, linked through
# `moreLinkObjs` instead of built by the current facet job, is rejected; so is a configuration
# option of a library that shares its name with a library of another package.
replay_rejects leftover "is not a native object of a module linked into \`staleapp\`" \
  lake -R -K leftover=1 run asm_extern_imagecheck staleapp
# A failed image check leaves no record of the target behind (`staleapp` was image-checked above).
[ ! -e "$img/exe/asm_extern_image_fixture/staleapp/image.json" ] && echo "ok: no stale record" ||
  { echo "FAIL: a failed image check left the record of staleapp"; fail=1; }
lake -R build staleapp > /dev/null
replay_rejects samelib "\`-DSAMELIB_OPTION=1\` is not allowed" \
  lake run asm_extern_imagecheck samelibapp

# Fixture 4e: with the override check disabled, a prototype whose compiled code differs from
# its definition builds, and the generated difftest reports the mismatch.
lake build difftest difftest_csimp > /dev/null
if out=$(.lake/build/bin/difftest); then
  echo "FAIL: 4e: the difftest found no mismatch"; fail=1
elif grep -qF "on x = 0, the routine \`asm_extern_Override_inc\` returns 1, but the compiled \
prototype \`Override.incImpl\` returns 2" <<< "$out" &&
    grep -qF "ok: AsmExternTests.Inc.inc " <<< "$out"; then
  echo "ok: 4e"
else
  echo "FAIL: 4e:"; echo "$out"; fail=1
fi

# Fixture 4f: a `@[csimp]` lemma after the attribute makes the compiled prototype call the routine;
# the difftest's probe stops it (exit code 3) instead of comparing the routine with itself.
code=0
out=$(.lake/build/bin/difftest_csimp 2>&1) || code=$?
if [ "$code" -eq 3 ] && grep -qF "FAIL: Override.inc2: the compiled prototype \`Override.incTwin\` \
reached the routine's code (\`asm_extern_Override_inc2\`)" <<< "$out"; then
  echo "ok: 4f"
else
  echo "FAIL: 4f (exit code $code):"; echo "$out"; fail=1
fi

# Incompatible→clean: a caller object built under an untraced option (left in `.lake` by an
# earlier build, which the threat model includes) is detected; removing it and building again
# checks.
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
./$app/elf/app > /dev/null
echo "ok: clean"

settle
exit $fail
