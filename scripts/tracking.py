# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
"""The dependency-tracking job.

    python3 -I scripts/tracking.py [--root DIR] [--repo OWNER/NAME] [--dry-run]
                                   [--fixture FILE]

1. Reads the table of DEPENDENCIES.md and every `TRACKING: OWNER/REPO#N` breadcrumb in the
   tracked files (Markdown excluded: it describes the breadcrumbs). A row is tracked when its
   Status starts with "in use"; its "Waiting on" column names the upstream PR. A row whose
   Status starts with "fork only" is a change of ours in a pinned fork that has no upstream PR
   yet: it is not queried, and it must name no PR (one that does is "in use"). Rows with any
   other status (such as "not yet depended on", for a draft PR nothing pins yet, or "not yet
   required") are skipped and never queried.
2. Checks that the two agree: every breadcrumb names the PR of a tracked row, and every tracked
   row with a PR has a breadcrumb. A disagreement is an error.
3. Queries each tracked PR with `gh api repos/OWNER/REPO/pulls/N`. When one is merged or closed,
   it opens an issue in --repo saying "Switch dependency X back to main", or, if an issue for
   that PR exists already (found by a marker in its body), updates it, reopening it if it was
   closed (the row is still in DEPENDENCIES.md, so the switch has not happened). There is
   never more than one issue per PR.

--dry-run makes no change and prints what it would do. --fixture FILE replaces every `gh` call
with the responses in FILE, a JSON object {"pulls": {"OWNER/REPO#N": PULL}, "issues": [ISSUE]},
and implies --dry-run; it is how tests/tracking/run.sh tests this script offline. The exit code
is 0 on success, 1 on an inconsistency or a failed query.
"""

import json
import os
import re
import subprocess
import sys

REF = re.compile(r"([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+)#([0-9]+)")
BREADCRUMB = re.compile(r"TRACKING:\s*([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+#[0-9]+)")
# Fixture trees of this script's own tests, whose breadcrumbs are not this repository's, and the
# manual's transcripts, records of past sessions that quote the lakefile of their time.
EXCLUDED_PREFIXES = ("tests/tracking/", "manual/transcripts/")


def marker(ref):
    return f"<!-- asm_extern dependency tracking: {ref} -->"


class Gh:
    """`gh api`, or the responses of a fixture."""

    def __init__(self, fixture=None):
        self.fixture = fixture

    def api(self, path, method="GET", fields=None, paginate=False):
        if self.fixture is not None:
            raise AssertionError("no API call is made in fixture mode")
        cmd = ["gh", "api", "-X", method, path]
        if paginate:
            cmd.append("--paginate")
        for k, v in (fields or {}).items():
            cmd += ["-f", f"{k}={v}"]
        out = subprocess.run(cmd, check=True, capture_output=True, text=True).stdout
        if paginate:
            # `--paginate` concatenates the pages' JSON arrays.
            items, dec, i = [], json.JSONDecoder(), 0
            while i < len(out):
                if out[i].isspace():
                    i += 1
                    continue
                page, i = dec.raw_decode(out, i)
                items += page
            return items
        return json.loads(out) if out.strip() else None

    def pull(self, ref):
        if self.fixture is not None:
            return self.fixture["pulls"][ref]
        owner_repo, num = ref.split("#")
        return self.api(f"repos/{owner_repo}/pulls/{num}")

    def issues(self, repo):
        if self.fixture is not None:
            return self.fixture.get("issues", [])
        items = self.api(f"repos/{repo}/issues?state=all&per_page=100", paginate=True)
        return [i for i in items if "pull_request" not in i]


def list_files(root):
    try:
        top = subprocess.run(["git", "-C", root, "rev-parse", "--show-toplevel"],
                             check=True, capture_output=True, text=True).stdout.strip()
    except (subprocess.CalledProcessError, FileNotFoundError):
        top = None
    if top and os.path.realpath(top) == os.path.realpath(root):
        out = subprocess.run(["git", "-C", root, "ls-files"], check=True, capture_output=True,
                             text=True).stdout
        return [f for f in out.split("\n") if f]
    files = []
    for d, dirs, fs in os.walk(root):
        dirs[:] = [x for x in dirs if x not in (".git", ".lake")]
        files += [os.path.relpath(os.path.join(d, f), root) for f in fs]
    return sorted(files)


def read_table(path):
    """The rows of the first table of DEPENDENCIES.md whose header starts with `Dependency`."""
    rows, header = [], None
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line.startswith("|"):
                if header is not None and rows:
                    break
                continue
            cells = [c.strip() for c in line.strip("|").split("|")]
            if header is None:
                if cells and cells[0] == "Dependency":
                    header = cells
                continue
            if all(set(c) <= set("-: ") for c in cells):
                continue
            rows.append(dict(zip(header, cells)))
    if header is None:
        raise SystemExit(f"tracking: error: no dependency table in {path}")
    for col in ("Dependency", "Waiting on", "Status"):
        if col not in header:
            raise SystemExit(f"tracking: error: the table in {path} has no column `{col}`")
    return rows


def plain(cell):
    """A table cell without Markdown links and code marks, for titles."""
    return re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", cell).replace("`", "")


def issue_text(row, ref, pull):
    merged = bool(pull.get("merged_at"))
    dep = plain(row["Dependency"])
    title = f"Switch dependency {dep} back to main"
    what = (f"merged at {pull['merged_at']} (merge commit `{pull.get('merge_commit_sha')}`)"
            if merged else f"closed without merging at {pull.get('closed_at')}")
    target = plain(row.get("Switch to", "main"))
    body = "\n".join([
        marker(ref),
        f"The upstream PR {ref} that the dependency **{dep}** waits on was {what}.",
        "",
        f"- Pinned to: {plain(row.get('Pinned to', '?'))}",
        f"- Switch to: {target}" + ("" if merged else
                                     " (the PR was not merged: decide what to pin instead)"),
        "",
        "Switch the dependency back to main in its own PR, which removes or updates the row in "
        "`DEPENDENCIES.md` and the `TRACKING:` breadcrumb on the `require` in the same commit "
        "(`grep -rn TRACKING`).",
        "",
        "Opened by the weekly dependency-tracking job (`.github/workflows/tracking.yml`). "
        "It updates this issue rather than opening another, and reopens it while the row is "
        "still in `DEPENDENCIES.md`.",
    ])
    return title, body


def main(argv):
    root, repo, dry_run, fixture = ".", os.environ.get("GITHUB_REPOSITORY"), False, None
    args = argv[1:]
    while args:
        if args[0] == "--root" and len(args) > 1:
            root, args = args[1], args[2:]
        elif args[0] == "--repo" and len(args) > 1:
            repo, args = args[1], args[2:]
        elif args[0] == "--dry-run":
            dry_run, args = True, args[1:]
        elif args[0] == "--fixture" and len(args) > 1:
            with open(args[1], encoding="utf-8") as f:
                fixture = json.load(f)
            dry_run, args = True, args[2:]
        else:
            print(__doc__, file=sys.stderr)
            return 2
    gh = Gh(fixture)
    errors = []

    rows = read_table(os.path.join(root, "DEPENDENCIES.md"))
    tracked = {}
    for row in rows:
        refs = ["#".join(m) for m in REF.findall(row["Waiting on"])]
        status = plain(row["Status"])
        if status.startswith("fork only") and refs:
            errors.append(f"the row `{plain(row['Dependency'])}` is fork only but names the PR "
                          f"{', '.join(refs)}; a row waiting on a PR is in use")
        if not status.startswith("in use"):
            what = ", ".join(refs) if refs else "no PR"
            print(f"skip: {plain(row['Dependency'])} ({what}): {status}")
            continue
        if not refs:
            errors.append(f"the row `{plain(row['Dependency'])}` is in use but names no PR "
                          "it waits on")
        for ref in refs:
            tracked[ref] = row

    crumbs = {}
    for f in list_files(root):
        if f.endswith(".md") or f.startswith(EXCLUDED_PREFIXES) or f == "scripts/tracking.py":
            continue
        try:
            with open(os.path.join(root, f), encoding="utf-8") as fh:
                lines = fh.read().split("\n")
        except (UnicodeDecodeError, OSError):
            continue
        for i, line in enumerate(lines, 1):
            for ref in BREADCRUMB.findall(line):
                crumbs.setdefault(ref, []).append(f"{f}:{i}")
    for ref, where in sorted(crumbs.items()):
        if ref not in tracked:
            errors.append(f"the breadcrumb `TRACKING: {ref}` ({', '.join(where)}) has no row in "
                          "use in DEPENDENCIES.md")
    for ref, row in sorted(tracked.items()):
        if ref not in crumbs:
            errors.append(f"the row `{plain(row['Dependency'])}` waits on {ref} but no "
                          "`TRACKING:` breadcrumb names it")
        else:
            print(f"track: {plain(row['Dependency'])}: {ref} ({', '.join(crumbs[ref])})")

    if errors:
        for e in errors:
            print(f"tracking: error: {e}", file=sys.stderr)
        return 1
    if not repo and not dry_run:
        print("tracking: error: --repo (or GITHUB_REPOSITORY) is required", file=sys.stderr)
        return 1

    existing = None
    for ref, row in sorted(tracked.items()):
        try:
            pull = gh.pull(ref)
        except subprocess.CalledProcessError as e:
            print(f"tracking: error: cannot query {ref}: {e.stderr.strip()}", file=sys.stderr)
            return 1
        state = "merged" if pull.get("merged_at") else pull["state"]
        print(f"{ref}: {state}")
        if pull["state"] != "closed":
            continue
        title, body = issue_text(row, ref, pull)
        if existing is None:
            existing = gh.issues(repo) if (repo or fixture is not None) else []
        found = [i for i in existing if marker(ref) in (i.get("body") or "")]
        found.sort(key=lambda i: i["number"])
        if found:
            issue = found[0]
            verb = "update" if issue["state"] == "open" else "reopen"
            print(f"  {'would ' if dry_run else ''}{verb} issue #{issue['number']}: {title}")
            if not dry_run:
                gh.api(f"repos/{repo}/issues/{issue['number']}", method="PATCH",
                       fields={"title": title, "body": body, "state": "open"})
        else:
            print(f"  {'would ' if dry_run else ''}open an issue: {title}")
            if not dry_run:
                gh.api(f"repos/{repo}/issues", method="POST", fields={"title": title, "body": body})
            elif fixture is None:
                print("  " + body.replace("\n", "\n  "))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
