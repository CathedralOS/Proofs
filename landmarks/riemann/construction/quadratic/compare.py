"""Compare the same splitting claim on the upstream project's own Lean toolchain."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path[:0] = [str(HERE.parents[1]), str(ROOT / "tools/dependencies")]
from baseline import PIN, REPO
from measure import count, graph_from_lines, reachable, summarize
from reflection.factors.check import translated

PROJECT = REPO / "grh"
MODULE = "Lib.General.NumberTheory.ImaginaryQuadraticField"
ROOTS = ("Comparison.viaPlaces", "Comparison.direct")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def source(work):
    omega = (HERE / "conjugate.omg").read_text()
    direct = (HERE / "Split.lean").read_text()
    # Both routes use the same upstream QuadField, conjugation and norm lemma.
    body = direct[direct.index("noncomputable section"):].replace("Quadratic.QuadField", "New.QuadField")
    return (f"import {MODULE}\n" + translated(omega, work) + body
            + (HERE / "Comparison.lean").read_text())


def run(directory, *command, env=None):
    return subprocess.check_output(command, cwd=directory, env=env, text=True).strip()


def revision(directory):
    return run(directory, "git", "rev-parse", "HEAD")


def compare(graph):
    results = []
    for root in ROOTS:
        result = summarize(graph, root, AXIOMS)
        if result["refused"] or set(result["axioms"]) != AXIOMS:
            raise ValueError(f"Changed axioms for {root}")
        visited = reachable(graph, [root])
        result["including_field_module"] = count(graph, {
            name for name in visited if graph[name]["module"] in {"Comparison", MODULE}
        })
        results.append(result)
    places, direct = (reachable(graph, [name]) for name in ROOTS)
    if "New.QuadField.q_eq_iff_chiK_ne_neg_one" not in places - direct:
        raise ValueError("Expected the residue degree computation only in the finite-place argument")
    if "Transported.conjugate_difference" not in direct - places:
        raise ValueError("Expected the Omega conjugation proof only in the direct argument")
    return results


def measure(work):
    mathlib = PROJECT / ".lake/packages/mathlib"
    packages = json.loads((PROJECT / "lake-manifest.json").read_text())["packages"]
    expected = next(entry["rev"] for entry in packages if entry["name"] == "mathlib")
    pin = (ROOT / "omega-revision").read_text().strip()
    if revision(REPO) != PIN or revision(mathlib) != expected or revision(ROOT / ".omega") != pin:
        raise ValueError("Expected the pinned Omega, grh-lean and upstream Mathlib checkouts")
    toolchain = (PROJECT / "lean-toolchain").read_text().strip().split(":v")[-1]
    version = run(PROJECT, "lean", "--version")
    if not version.startswith(f"Lean (version {toolchain},"):
        raise ValueError(f"Run with upstream Lean {toolchain}")
    prefix = Path(run(PROJECT, "lean", "--print-prefix"))
    lean, leanc = prefix / "bin/lean", prefix / "bin/leanc"
    path = work / "Comparison.lean"
    path.write_text(source(work))
    output = run(PROJECT, "lake", "env", lean, "-j1", "-R", work, "-o", path.with_suffix(".olean"), path)
    for name in ROOTS:
        if f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in output.splitlines():
            raise ValueError(output)

    # Walk both roots once. Build the visitor with the same Lean as the input.
    visitor = ROOT / "tools/dependencies/Closure.lean"
    run(work, lean, "-j1", "-R", visitor.parent, "-c", "Closure.c", visitor)
    run(work, leanc, "-O2", "-o", "closure", "Closure.c")
    raw = run(PROJECT, "lake", "env", work / "closure", work, "Comparison", *ROOTS,
              env=dict(os.environ, LEAN_SYSROOT=str(prefix)))
    return {"grh_commit": PIN, "mathlib_commit": expected, "omega": pin, "lean": toolchain,
            "source_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "results": compare(graph_from_lines(raw))}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="require the recorded measurements")
    args = parser.parse_args()
    with TemporaryDirectory(dir=ROOT / ".out") as directory:
        report = measure(Path(directory))
    if args.check and report != json.loads((HERE / "comparison.json").read_text()):
        raise SystemExit("Changed splitting proof comparison")
    print(json.dumps(report, indent=2))
