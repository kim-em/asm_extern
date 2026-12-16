# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""The outcome of each case of one `lake build` of several fixture cases that must fail.

    python3 -I tests/lake_batch.py LOG CASES

LOG is the output of one `lake build` of the targets of every case in CASES. Each line of CASES is
`NAME<TAB>JOBS<TAB>MESSAGE`: JOBS is a space-separated list of job names, a job belonging to the
case if its name is one of them or starts with one followed by `:` (for a module `M`, `M` itself
and its facets `M:…`; for a library, `PACKAGE/LIBRARY`, its facets); MESSAGE is the text that the
case's failing build must print.

Lake prints the log of each job that logged something under a line `✖ [i/n] VERB JOB` (or `⚠`,
`ℹ`, `✔` for lower levels), and lists every job that logged an error under `Some required targets
logged failures:`. A case passes if a job of it failed and the log of one of its failed jobs
contains MESSAGE. Every failed job must belong to a case: a failure of any other job (one that the
cases share, say) fails the batch, as it would fail the build of each case alone. Prints
`ok: NAME fails: MESSAGE` or `FAIL: …` per case, as the fixture scripts do, and exits with 1 if
any case failed.
"""
import re
import sys

log_file, cases_file = sys.argv[1:]
cases = []
for line in open(cases_file, encoding="utf-8").read().splitlines():
    name, jobs, message = line.split("\t")
    cases.append((name, jobs.split(), message))

header = re.compile(r"^[✖⚠ℹ✔] \[\d+/\d+\] \S+ (\S+)")
sections = []  # [job, failed, lines]
failed_jobs = []
in_failures = False
for line in open(log_file, encoding="utf-8", errors="replace").read().splitlines():
    if line == "Some required targets logged failures:":
        in_failures = True
        continue
    if in_failures:
        if line.startswith("- "):
            failed_jobs.append(line[2:])
            continue
        in_failures = False
    m = header.match(line)
    if m:
        sections.append([m.group(1), line.startswith("✖"), []])
    elif sections:
        sections[-1][2].append(line)
failed_jobs += [job for job, failed, _ in sections if failed]


def belongs(job, jobs):
    return any(job == j or job.startswith(j + ":") for j in jobs)


def show(job):
    for j, _, text in sections:
        if j == job:
            print(f"[{j}]")
            print("\n".join(text))


fail = 0
for name, jobs, message in cases:
    mine = [s for s in sections if s[1] and belongs(s[0], jobs)]
    if not any(belongs(j, jobs) for j in failed_jobs):
        print(f"FAIL: {name} builds, but must fail with: {message}")
        fail = 1
    elif any(message in "\n".join(text) for _, _, text in mine):
        print(f"ok: {name} fails: {message}")
    else:
        print(f"FAIL: {name} fails, but without the message: {message}")
        for job in dict.fromkeys(j for j in failed_jobs if belongs(j, jobs)):
            show(job)
        fail = 1

for job in dict.fromkeys(failed_jobs):
    if not any(belongs(job, jobs) for _, jobs, _ in cases):
        print(f"FAIL: the job {job} failed, but belongs to no case:")
        show(job)
        fail = 1

sys.exit(fail)
