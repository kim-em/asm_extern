#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# The image check of an in-place routine, which has a fallback symbol. The routine
# `asm_extern_foo` of `../objcheck/fallback` (the guard `cmpl $1, (%rdi)`, then `jne .Lfb` to the
# stub `.Lfb: jmp asm_extern__fallback_foo`) is object-checked and aggregated as the `asm_extern.o`
# facet does it; the reader's records, the binding and the request are written by hand for a
# module `Fb.Mod` whose C object (`fallback/fb.c`) defines the fallback symbol, as the exported
# function of the generated wrapper `Fb.foo._asm_fallback` would. Each
# image is linked with LLD, as the checked link does, and must be accepted, or rejected with the
# expected message; each rejection names the change to the checker that would let it through
# (the mutant it kills). Run from the package root after `lake build`.
set -euo pipefail
cd "$(dirname "$0")"
root=$(cd ../.. && pwd)
objcheck=$root/.lake/build/bin/asm_extern_objcheck
check=$root/.lake/build/bin/asm_extern_imagecheck
clang="$(lean --print-prefix)/bin/clang"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
fail=0
# The C compiler's flags for Lean's C (`-ffunction-sections`, `-fvisibility=hidden`, ...), without
# CET marking.
cflags="$(leanc --print-cflags) -O2 -fcf-protection=none"
F=asm_extern__fallback_foo

# The routine's object, its evidence, the aggregate and its member record.
mkdir -p "$t/agg"
python3 -I -c 'import sys; print(open(sys.argv[1]).read().replace("@BODY@", sys.argv[2]), end="")' \
  ../objcheck/fallback/routine.s.in \
  $'\tcmpl\t$1, (%rdi)\n\tjne\t.Lfb\n\tmovq\t%rdi, %rax\n\tjmp\t.Ldone\n.Lfb:\n\tjmp\t'"$F"$'\n.Ldone:\n\tret' \
  > "$t/agg/asm_extern_foo.s"
as --64 -mx86-used-note=no --fatal-warnings -o "$t/agg/asm_extern_foo.o" "$t/agg/asm_extern_foo.s"
"$objcheck" --evidence "$t/agg/asm_extern_foo.evidence.json" ../objcheck/fallback/stub.json \
  "$t/agg/asm_extern_foo.o" > /dev/null
ld -r -o "$t/agg/asm_extern.o" "$t/agg/asm_extern_foo.o"
"$objcheck" --aggregate "$t/agg/members.json" "$t/agg/asm_extern.o" \
  "$t/agg/asm_extern_foo.evidence.json" > /dev/null
# The reader's records and inventory, and the aggregate's binding to them.
python3 -I - "$t" ../objcheck/fallback/stub.json <<'PY'
import hashlib, json, os, sys
t, expected = sys.argv[1:]
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
mod = ["Fb", "Mod"]
routine = dict(symbol="asm_extern_foo", module=mod, decl=["Fb", "foo"],
               certificate=["Fb", "foo", "_asm_verified"], typeHash="0")
os.makedirs(t + "/scan/modules")
rec = t + "/scan/modules/Fb.Mod.json"
wrapper = dict(decl=["Fb", "foo", "_asm_fallback"],
               cPrototype="lean_object* asm_extern__fallback_foo(lean_object*);")
json.dump(dict(module=mod, routines=[dict(routine, cPrototype="lean_object* asm_extern_foo(lean_object*);",
                                          expected=json.load(open(expected)), wrapper=wrapper)]),
          open(rec, "w"))
inv = t + "/scan/inventory.json"
json.dump(dict(schema="asm_extern.inventory", version=1,
               records=[dict(module=mod, sha256=sha(rec))], routines=[routine]), open(inv, "w"))
agg = t + "/agg/asm_extern.o"
ev = t + "/agg/asm_extern_foo.evidence.json"
json.dump(dict(schema="asm_extern.aggregate-binding", version=1, aggregate=agg, module=mod,
               sha256=sha(agg), records=dict(sha256=sha(rec)), inventory=dict(path=inv, sha256=sha(inv)),
               members=dict(sha256=sha(t + "/agg/members.json")),
               evidence=[dict(symbol="asm_extern_foo", evidence=ev, sha256=sha(ev))]),
          open(t + "/agg/binding.json", "w"))
PY

# `link NAME CALLERS OBJECTS -- FLAGS...`: link OBJECTS and the aggregate into `$t/NAME/img`, with
# the checked link's diagnostics, and write the request `$t/NAME.json`. CALLERS lists the checked
# caller objects as `MODULE=OBJECT=C-FILE`, separated by spaces.
link() {
  local name=$1 callers=$2 objs=()
  shift 2
  while [ "$1" != -- ]; do objs+=("$1"); shift; done
  shift
  mkdir -p "$t/$name"
  "$clang" -fuse-ld=lld -o "$t/$name/img" "${objs[@]}" "$t/agg/asm_extern.o" "$@" \
    -Wl,-Map="$t/$name/link.map" -Wl,--trace -Wl,--print-gc-sections -Wl,-y,asm_extern_foo \
    -Wl,-y,$F > "$t/$name/link.out"
  request "$name" "$t/$name/img" "$callers" "$name"
}
# `request NAME IMAGE CALLERS LINK`: the request for IMAGE, with the map and the linker output of
# the link `$t/LINK`.
request() {
  python3 -I - "$t" "$@" <<'PY'
import hashlib, json, sys
t, name, image, callers, link = sys.argv[1:]
agg = t + "/agg/asm_extern.o"
r = dict(schema="asm_extern.imagecheck-request", version=1, name=name, image=image,
         map=f"{t}/{link}/link.map", linkerOutput=f"{t}/{link}/link.out",
         scan=t + "/scan", libraryInventories=[t + "/scan/inventory.json"],
         aggregates=[dict(module=["Fb", "Mod"], path=agg,
                          sha256=hashlib.sha256(open(agg, "rb").read()).hexdigest())],
         callers=[dict(module=m.split("."), object=o, c=c)
                  for m, o, c in (x.split("=") for x in callers.split())],
         report=f"{t}/{name}.report")
json.dump(r, open(f"{t}/{name}.json", "w"))
PY
}
accept() { # NAME EXPECTED-OUTPUT
  if "$check" "$t/$1.json" > "$t/out" 2>&1 && grep -qF -- "$2" "$t/out"; then echo "ok: $1"
  else echo "FAIL: $1 (expected acceptance with \`$2\`): $(cat "$t/out")"; fail=1; fi
}
reject() { # NAME EXPECTED-MESSAGE
  local rc=0
  "$check" "$t/$1.json" > "$t/out" 2>&1 || rc=$?
  if [ "$rc" = 1 ] && grep -qF -- "$2" "$t/out"; then echo "ok: $1"
  else echo "FAIL: $1 (exit $rc, expected \`$2\`): $(cat "$t/out")"; fail=1; fi
}

fb=Fb.Mod="$t/fb.o"="$PWD/fallback/fb.c"
fbnone=Fb.Mod="$t/fb-none.o"="$PWD/fallback/fb.c"
cc $cflags -c -o "$t/fb.o" fallback/fb.c
cc $cflags -c -DNO_FALLBACK -o "$t/fb-none.o" fallback/fb.c
cp "$t/fb.o" "$t/fb-pic.o"
cc $cflags -c -o "$t/other.o" fallback/other.c
cc $cflags -c -DEVIL -o "$t/evil.o" fallback/other.c

# Accepted: a PIE, in which the jump resolves directly to the definition in `fb.o`; it runs both
# paths (an object with reference count 1 is returned by the routine, one with count 2 by the
# fallback).
link pie "$fb" "$t/fb.o" -- -pie
accept pie "image-checked"
"$t/pie/img" && echo "ok: pie runs both paths" || { echo "FAIL: pie: wrong result"; fail=1; }
# A shared library in which the fallback symbol is not preemptible: the jump is direct. (Only a
# hand link gives this: the checked link of `LIB:shared` passes no `-Bsymbolic-functions`.)
link symbolic "Fb.Mod=$t/fb-pic.o=$PWD/fallback/fb.c" "$t/fb-pic.o" -- -shared \
  -Wl,-Bsymbolic-functions
accept symbolic "image-checked"

# Rejected. A shared library with a default-visibility fallback symbol: LLD links the jump to a
# PLT stub, bound by a JUMP_SLOT relocation (mutant: the image kind or the PLT is not considered).
link shared "Fb.Mod=$t/fb-pic.o=$PWD/fallback/fb.c" "$t/fb-pic.o" -- -shared
reject shared "binds the fallback symbol \`$F\` at load time (a R_X86_64_JUMP_SLOT"
# The PIE with the jump's displacement changed by 16: the 4 bytes are exempt from the byte
# comparison, so only the resolution check sees it (mutant: the displacement is not resolved).
python3 -I elfpatch.py rel32 "$t/pie/img" "$t/rel32.img" asm_extern_foo:11
request rel32 "$t/rel32.img" "$fb" pie
reject rel32 "resolves to"
# The fallback symbol defined in an object that is not the declaring module's, unchecked or the
# checked C object of another module (mutant: any input may provide the definition). The map's
# `.text.F` rejects both first; the input symbol tables and the C files are checked as well.
link other "$fbnone" "$t/fb-none.o" "$t/other.o" -- -pie
reject other "the section \`.text.$F\` comes from \`$t/other.o\`, which is not the C object of \`Fb.Mod\`"
link other-caller "$fbnone Other.Mod=$t/other.o=$PWD/fallback/other.c" "$t/fb-none.o" "$t/other.o" -- -pie
reject other-caller "the section \`.text.$F\` comes from \`$t/other.o\`, which is not the C object of \`Fb.Mod\`"
# Two definitions: the PIE with another function of `.symtab` renamed to the fallback symbol
# (mutant: the first definition by name is taken).
python3 -I elfpatch.py sym-dup "$t/pie/img" "$t/two.img" "$F"
request two "$t/two.img" "$fb" pie
reject two "has 2 definitions of the fallback symbol \`$F\`"
# The fallback symbol made another function by the link: `--defsym`, and an assignment in a
# linker script given as an input. The jump resolves to `.symtab`'s `F`, which is `evil`; the trace
# shows the extra definitions, and the map places `fb.o`'s `.text.F` elsewhere (mutant: `.symtab`'s
# `F` is trusted to be the caller object's definition).
link defsym "$fb" "$t/fb.o" "$t/evil.o" -- -pie -Wl,--defsym=$F=evil
reject defsym "the linker's symbol trace has 3 definitions of the fallback symbol \`$F\`, not one"
printf '%s = evil;\n' "$F" > "$t/assign.lds"
link script "$fb" "$t/fb.o" "$t/evil.o" "$t/assign.lds" -- -pie
reject script "the linker's symbol trace has 3 definitions of the fallback symbol \`$F\`, not one"
# The trace without the extra definitions: the map check alone rejects it.
grep -v -e '^<internal>: definition of' -e '^--defsym: definition of' "$t/defsym/link.out" \
  > "$t/defsym/notrace.out"
mkdir -p "$t/defsym-map"
cp "$t/defsym/link.map" "$t/defsym-map/link.map"
cp "$t/defsym/notrace.out" "$t/defsym-map/link.out"
request defsym-map "$t/defsym/img" "$fb" defsym-map
reject defsym-map "does not place the section \`.text.$F\` of the C object of \`Fb.Mod\` once, at the address"
# The declaring module's C file with the fallback symbol's declaration changed, or removed (mutant:
# the C declaration of the fallback is not compared with the wrapper's final signature).
sed 's/^LEAN_EXPORT lean_object\* asm_extern__fallback_foo(lean_object\*);$/LEAN_EXPORT lean_object* asm_extern__fallback_foo(lean_object*, uint8_t);/' \
  fallback/fb.c > "$t/fb-decl.c"
request decl "$t/pie/img" "Fb.Mod=$t/fb.o=$t/fb-decl.c" pie
reject decl "declares \`LEAN_EXPORT lean_object* $F(lean_object*, uint8_t);\`, but the final signature of the fallback wrapper \`Fb.foo._asm_fallback\` gives \`LEAN_EXPORT lean_object* $F(lean_object*);\`"
grep -v '^LEAN_EXPORT lean_object\* asm_extern__fallback_foo(lean_object\*);$' fallback/fb.c > "$t/fb-nodecl.c"
request nodecl "$t/pie/img" "Fb.Mod=$t/fb.o=$t/fb-nodecl.c" pie
reject nodecl "does not declare the fallback symbol \`$F\`"
exit $fail
