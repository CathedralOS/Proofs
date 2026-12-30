"""Summarize checked registrations in one or more disjoint verification runs."""
import argparse
from collections import Counter
import json
from pathlib import Path

from .ports import PORTS
from .report import digest


def read_run(root, directory, registry):
    report = json.loads((directory / "report.json").read_text())
    for pin in ("omega", "mathlib"):
        if pin == "mathlib" and report[pin] is None:
            continue
        if report[pin] != (root / f"{pin}-revision").read_text().strip():
            raise ValueError(f"Different {pin} pin in {directory}")
    expected = set()
    rows = []
    for row in report["ports"]:
        name = row["name"]
        port = registry[name]
        out = directory / name
        folder = Path("mathematics") / (port.source_directory or name)
        paths = {
            "reference": f"lean/{port.lean_file}.lean",
            "source": str(folder / port.source_name),
            "imports": [str(folder / p) for p in port.source_dependencies],
        }
        if port.replay and not port.run_source:
            paths["caller"] = str(folder / port.saved_caller)
        for key, value in paths.items():
            if value != row[key]:
                raise ValueError(f"Different {key} for {name}")
            expected.update(value if isinstance(value, list) else [value])
        if port.mathlib_module and not report["mathlib"]:
            raise ValueError(f"Missing Mathlib revision for {name}")
        if (row["executed"] != (port.replay or port.run_source) or row["replayed"] != port.replay
                or row["reference_kind"] != ("local" if port.local_reference else "upstream")):
            raise ValueError(f"Different verification scope for {name}")
        if (out / "lean.log").read_text().splitlines()[0] != report["lean"]:
            raise ValueError(f"Different Lean version for {name}")
        if "compiled " not in (out / "omega-check.log").read_text():
            raise ValueError(f"Missing source check for {name}")
        negatives = list(out.glob("negative-*/omega-refusal.log"))
        if not negatives or len(negatives) != row["refusals"] or any(not f.stat().st_size for f in negatives):
            raise ValueError(f"Missing refusal for {name}")
        if row["executed"]:
            if digest(out / "theorem.psi") != row["artifact_sha256"]:
                raise ValueError(f"Changed artifact for {name}")
            if "Psi exit 0" not in (out / "omega-run.log").read_text().splitlines():
                raise ValueError(f"Missing successful execution for {name}")
        if port.replay:
            log = (out / "omega-replay.log").read_text()
            if f"{name}: saved proof accepted with " not in log or "same proof refused" not in log:
                raise ValueError(f"Missing replay verdict for {name}")
        rows.append(row)
    if {name: digest(root / name) for name in expected} != report["inputs_sha256"]:
        raise ValueError(f"Changed source inputs in {directory}")
    return report["lean"], rows


def summarize(root, directories, ports=PORTS):
    registry = {p.name: p for p in ports}
    seen, files, versions = set(), set(), set()
    totals = Counter()
    for directory in directories:
        lean, rows = read_run(root, directory, registry)
        versions.add(lean)
        for row in rows:
            name = row["name"]
            if name in seen:
                raise ValueError(f"Duplicate registration {name}")
            seen.add(name)
            files.add(row["source"])
            stage = "replayed" if row["replayed"] else "executed_only" if row["executed"] else "source_only"
            totals[stage] += 1
            totals[row["reference_kind"]] += 1
            totals["negative_controls"] += row["refusals"]
    if len(versions) != 1:
        raise ValueError("Expected a single Lean version")
    return {"registrations": len(seen), "uncovered": len(registry) - len(seen),
            "omega_source_files": len(files), "runs": len(directories), **totals}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directories", nargs="+", type=Path)
    args = parser.parse_args()
    result = summarize(Path(__file__).resolve().parents[1], args.directories)
    print(json.dumps(result, sort_keys=True, indent=2))
