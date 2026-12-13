# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
"""The source checks of `scripts/audit.sh`.

    python3 -I scripts/audit_sources.py ROOT [--allow-sorry PATH]... [--library PREFIX]... < FILES

FILES is a list of paths relative to ROOT, one per line. Three checks:

- `sorry`: no `sorry` or `admit` outside the allowed paths, each of which must still contain
  one (so the allow list cannot go stale);
- `native`: no `native_decide`, `bv_decide`, `bv_check`, `decide +native`, `ofReduceBool`,
  `ofReduceNat`, `reduceBool`, `reduceNat` or `trustCompiler`, in any file;
- `override`: no `extern` or `implemented_by` token in the code of a Lean file of the library
  (a path starting with one of the PREFIXes), so no hand-written `@[extern]`,
  `attribute [extern]` or `@[implemented_by]` (`asm_extern_audit` checks the declarations
  themselves).

In a Lean file, comments and the text of string and character literals are not code and are not
scanned, except the `{...}` parts of a string, which may be interpolated code. Every other file is
scanned as it is. Each finding is printed as `PATH:LINE: ...`, and the exit code is 1 if there
was any.
"""

import re
import sys

IDENT = re.compile(r"[A-Za-z0-9_'!?·Ͱ-Ͽἀ-῿]")

SORRY = re.compile(r"(?<![A-Za-z0-9_'])(sorry|admit)(?![A-Za-z0-9_'!?])")
NATIVE = re.compile(
    r"(?<![A-Za-z0-9_'])(native_decide|bv_decide|bv_check|ofReduceBool|ofReduceNat|reduceBool"
    r"|reduceNat|trustCompiler)"
    r"|\+\s*native(?![A-Za-z0-9_'])"
)
OVERRIDE = re.compile(r"(?<![A-Za-z0-9_'.])(extern|implemented_by)(?![A-Za-z0-9_'!?])")
CHAR = re.compile(r"'(\\(x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")
RAW = re.compile(r'r(#*)"')


def lean_code(text):
    """`text` with comments and literal text blanked out (newlines kept, so line numbers stay)."""
    out = []
    i, n = 0, len(text)

    def blank(s):
        return "".join("\n" if c == "\n" else " " for c in s)

    def string_body(s):
        # Keep the balanced `{...}` parts of a string: they may be interpolated code.
        res, depth = [], 0
        for c in s:
            if c == "{":
                depth += 1
                res.append(" ")
            elif c == "}" and depth > 0:
                depth -= 1
                res.append(" ")
            else:
                res.append(c if depth > 0 or c == "\n" else " ")
        return "".join(res)

    while i < n:
        c = text[i]
        prev = text[i - 1] if i > 0 else " "
        if text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(blank(text[i:j]))
            i = j
        elif text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth > 0:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            out.append(blank(text[i:j]))
            i = j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            j = min(j + 1, n)
            out.append(" " + string_body(text[i + 1 : j - 1]) + " ")
            i = j
        elif c == "r" and not IDENT.match(prev) and RAW.match(text, i):
            hashes = RAW.match(text, i).group(1)
            close = '"' + hashes
            j = text.find(close, i + 2 + len(hashes))
            j = n if j < 0 else j + len(close)
            out.append(blank(text[i:j]))
            i = j
        elif c == "'" and not IDENT.match(prev) and CHAR.match(text, i):
            j = CHAR.match(text, i).end()
            out.append(blank(text[i:j]))
            i = j
        else:
            out.append(c)
            i += 1
    return "".join(out)


def findings(pattern, text):
    for m in pattern.finditer(text):
        yield text.count("\n", 0, m.start()) + 1, m.group(0)


def main(argv):
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    root = argv[1]
    allow = set()
    library = []
    args = argv[2:]
    while args:
        if args[0] == "--allow-sorry" and len(args) > 1:
            allow.add(args[1])
            args = args[2:]
        elif args[0] == "--library" and len(args) > 1:
            library.append(args[1])
            args = args[2:]
        else:
            print(__doc__, file=sys.stderr)
            return 2
    errors = []
    sorry_seen = set()
    count = 0
    for path in sys.stdin.read().split("\n"):
        if not path:
            continue
        try:
            with open(f"{root}/{path}", encoding="utf-8") as f:
                text = f.read()
        except UnicodeDecodeError:
            continue
        count += 1
        code = lean_code(text) if path.endswith(".lean") else text
        for line, tok in findings(SORRY, code):
            if path in allow:
                sorry_seen.add(path)
            else:
                errors.append(f"{path}:{line}: `{tok}` outside the allowed files (sorry check)")
        for line, tok in findings(NATIVE, code):
            errors.append(f"{path}:{line}: `{tok}` is not allowed anywhere (native check)")
        if path.endswith(".lean") and any(path.startswith(p) for p in library):
            for line, tok in findings(OVERRIDE, code):
                errors.append(f"{path}:{line}: `{tok}` in the library (override check)")
    for path in sorted(allow - sorry_seen):
        errors.append(f"{path}: allowed to contain `sorry` but has none; remove it from the "
                      "allow list (sorry check)")
    for e in errors:
        print(f"audit: error: {e}", file=sys.stderr)
    print(f"audit: sources: {count} file(s) scanned, {len(errors)} finding(s)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
