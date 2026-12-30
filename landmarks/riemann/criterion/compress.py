"""Measure Psi after inlining private helpers, preserving the public proof interfaces."""
import argparse
import hashlib
import json

from saved import HERE, ROOT, SOURCES, check, evidence, extract, tools, verify
from dependent import parse_omega, render
from inline import compact


def names(program):
    return [d.signature.name for d in program]


def compare_original(lean, directory, original, reduced):
    """Require a structural match after unfolding just the deleted names."""
    removed = [n for n in names(original) if n not in names(reduced)]
    library = ROOT / "tools/correspondence"
    text = (library / "Compare.lean").read_text() + (library / "Inline.lean").read_text()
    source = render(original, True).removeprefix("import Init.Prelude")
    small = render(reduced, True).removeprefix("import Init.Prelude")
    pairs = ", ".join(f"(`Compact.{n}, `Transported.{n})" for n in names(reduced))
    deleted = ", ".join(f"`Transported.{n}" for n in removed)
    invocation = f"\nrun_meta Compare.check [{pairs}]"
    path = directory / "Compare.lean"
    text += source + small.replace("Transported", "Compact")
    path.write_text(text + invocation + f" (Compare.expand [{deleted}])\n")
    report = verify.run([lean, "-j1", path], cwd=directory)
    if any(f"matched Compact.{n} with Transported.{n}" not in report.splitlines()
           for n in names(reduced)):
        raise ValueError(report)
    # Same theorem, but the proof must be structurally different before expansion.
    control = directory / "WithoutExpansion.lean"
    control.write_text(text + invocation + "\n")
    refusal = verify.run([lean, "-j1", control], cwd=directory, expected=(1,))
    if "different compiled proof body" not in refusal:
        raise ValueError(refusal)
    return removed


def measure(work):
    lean, pin, receiver = tools()
    report = {}
    for paths in SOURCES.values():
        for path in paths:
            original = parse_omega(path.read_text())
            # Preserve the additional independently challenged intermediate theorem.
            keep = ("impossible",) if "impossible" in names(original) else ()
            reduced = compact(original, keep=keep)
            if reduced == original:
                continue
            source = render(reduced, False)
            record, _ = extract(lean, receiver, work, path, source=source)
            directory = work / names(reduced)[-1]
            removed = compare_original(lean, directory, original, reduced)
            report[path.relative_to(ROOT).as_posix()] = {
                "removed": removed, "canonical_bytes_before": len(render(original, False).encode()),
                "canonical_bytes_after": len(source.encode()), "compact": record,
            }
    return {"omega": pin, "lean": verify.LEAN_COMMIT, "changes": report}


def totals(measured, baseline):
    for k in ("omega", "lean"):
        if measured[k] != baseline[k]:
            raise ValueError(f"Changed {k} revision")
    changes, proofs = measured["changes"], baseline["proofs"]
    sources = {path.relative_to(ROOT).as_posix(): path for paths in SOURCES.values() for path in paths}
    if sources.keys() != proofs.keys():
        raise ValueError("Changed proof set")
    for name, path in sources.items():
        if proofs[name]["source_sha256"] != hashlib.sha256(path.read_bytes()).hexdigest():
            raise ValueError(f"Changed original proof in {name}")
    if not changes or changes.keys() - proofs.keys():
        raise ValueError("Expected a nonempty subset of the baseline")
    for name, change in changes.items():
        if set(proofs[name]["definitions"]) - set(change["removed"]) != set(change["compact"]["definitions"]):
            raise ValueError(f"Unexpected definitions in {name}")
        if proofs[name]["independent_targets"] != change["compact"]["independent_targets"]:
            raise ValueError(f"Changed receiver targets for {name}")
    before = sum(p["psi_bytes"] for p in proofs.values())
    after = sum(changes[name]["compact"]["psi_bytes"] if name in changes else p["psi_bytes"]
                for name, p in proofs.items())
    return {"modules": len(proofs), "psi_bytes_before": before, "psi_bytes_after": after}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify the recorded measurement")
    args = parser.parse_args()
    work = evidence("compact-")
    result = measure(work)
    baseline = json.loads((HERE / check.Depth.SYSTEMS.replay_report).read_text())
    result.update(totals(result, baseline))
    (work / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    if args.check and result != json.loads((HERE / "reports/compact.json").read_text()):
        raise SystemExit("Changed inlining result")
    print(f"Psi for {result['modules']} modules: {result['psi_bytes_before']} to {result['psi_bytes_after']} bytes.")
