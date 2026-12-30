"""Measure the frozen Lean sources, including every local module imported by Main."""
import argparse
import io
import json
import re
import subprocess
import tarfile
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent
UPSTREAM = HERE.parents[1] / ".out" / "upstream"
REPO = UPSTREAM / "grh-lean"
PIN = "72fead102f663d5c7a407964a13dc0cf9d977207"
EDITIONS = ("grh", "grh-compact")


def sources(edition):
    """Read the pinned Git tree even when the working files have edits."""
    prefix = edition + "/src/"
    raw = subprocess.check_output(["git", "archive", "--format=tar", PIN, prefix], cwd=REPO)
    with tarfile.open(fileobj=io.BytesIO(raw)) as archive:
        return {entry.name[len(prefix):-5].replace("/", "."): archive.extractfile(entry).read()
                for entry in archive if entry.isfile() and entry.name.endswith(".lean")}


def measure(files):
    # The pinned editions use one unqualified import per line in their headers.
    imports = {}
    for name, data in files.items():
        deps = set()
        for line in re.findall(rb"^import (.+)$", data, re.MULTILINE):
            target = line.decode()
            if target in files:
                deps.add(target)
            elif not re.fullmatch(r"Mathlib(?:\.\w+)*", target):
                raise ValueError(f"{name}: unknown import {target}")
        imports[name] = deps

    depths = {}
    for name in TopologicalSorter(imports).static_order():
        depths[name] = 1 + max((depths[d] for d in imports[name]), default=0)

    seen = set()
    pending = ["Main"]
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(imports[name] - seen)

    def size(names):
        return dict(modules=len(names), bytes=sum(len(files[n]) for n in names),
                    lines=sum(len(files[n].splitlines()) for n in names))

    return {
        "all": size(files),
        "main_closure": size(seen),
        "local_edges": sum(len(imports[n]) for n in seen),
        "longest_chain_modules": depths["Main"],
        "sections": {section: size([n for n in seen if n.split(".")[0] == section])
                     for section in sorted({n.split(".")[0] for n in seen})},
    }


def baseline():
    results = {"revision": PIN}
    statements = set()
    for edition in EDITIONS:
        files = sources(edition)
        statements.add(files["Statements"])
        results[edition] = measure(files)
    if len(statements) != 1:
        raise ValueError("The editions differ in Statements.lean")
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the recorded baseline")
    args = parser.parse_args()
    report = baseline()
    if args.check:
        if json.loads((HERE / "baseline.json").read_text()) != report:
            raise SystemExit("Riemann source metrics differ from the recorded baseline")
        print(f"Both editions match the source baseline for {PIN}.")
    else:
        print(json.dumps(report, indent=2))
