"""Check extinction from a fresh or hash-verified transport replay."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "transport"))

from geometry import ENDPOINTS, PREFIX, atlas
from atlas import saved as replay
from compactness import (CACHE, MATHLIB, PROBLEMS, RELEASE, TOOLCHAIN, UPSTREAM,
                         build, checkout, verify)
from extinction import check
from inventory import read_headers
from transport import saved as transport

BASE = HERE.parent / "transport/saved.json"
WORK = atlas.WORK / "replay"
TARGET = "Poincare.from_extinction"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def verified_text(path, expected):
    data = path.read_bytes()
    if digest(data) != expected:
        raise ValueError(f"Changed transport input: {path}")
    return data.decode("utf-8")


def inputs(script, base, source):
    """Only a manifest-matched assembled script and its exact local modules can be reused."""
    hashes = base["generated_sha256"]
    previous = verified_text(script, hashes["TransportTarget"])
    generated = {name: verified_text(source / atlas.file(name), sha)
                 for name, sha in hashes.items() if name != "TransportTarget"}
    return previous, generated


def prepare(lean, release, script, generated):
    """Check the complete import closure, including the five extra cut-cap modules."""
    source = WORK / "src"
    graph = read_headers(source, lean, [str(atlas.file(n)) for n in generated])
    deps = set(read_headers(script.parent, lean, [script.name])[script.stem])
    deps.update(d for imports in graph.values() for d in imports)
    # Init and Lean.Util.FoldConsts ship with Lean, outside the Mathlib cache.
    deps = {d for d in deps - set(generated) if d.split(".", 1)[0] not in {"Init", "Lean"}}
    roots = {d for d in deps if d.startswith("DifferentialGeometry.")}
    project, env = build(lean, release, False, roots=sorted(roots), mathlib=sorted(deps - roots))
    atlas.compile_atlas(lean, project, env, generated, graph, source, WORK / "build",
                        endpoints=ENDPOINTS + (PREFIX + "Presentation",))
    return project, env


def paths(result, base):
    if replay.reached(result, "Poincare.from_presentation") != base["paths"]:
        raise ValueError("Transport proof paths changed")
    reached = replay.reached(result, TARGET)
    if set(reached) != set(base["paths"]):
        raise ValueError(f"Changed extinction dependencies: {set(reached) ^ set(base['paths'])}")
    return dict(sorted(reached.items()))


def run(work, reuse):
    base = json.loads(BASE.read_text())
    pins = {"omega": (replay.REPO / "omega-revision").read_text().strip(),
            "lean": verify.LEAN_COMMIT, "mathlib": MATHLIB, "geometry": RELEASE, "problem": PROBLEMS}
    if any(base[k] != v for k, v in pins.items()):
        raise ValueError("Transport pins changed")
    for path, proof in base["proofs"].items():
        verified_text(replay.REPO / path, proof["source_sha256"])
    if reuse is None:
        directory = replay.evidence("transport-")
        report = transport.run(directory)
        (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
        if report != base:
            raise ValueError("Fresh transport replay did not match its manifest")
        reuse = directory / "TransportTarget.lean"
    previous, generated = inputs(reuse, base, WORK / "src")
    lean, _ = verify.lean_toolchain()
    release = checkout(UPSTREAM, RELEASE, fetch=True, path=CACHE / "differential-geometry-4.36",
                       mathlib=MATHLIB, toolchain=TOOLCHAIN)
    script = work / "ExtinctionTarget.lean"
    script.write_text(check.extend(release, previous) + "\n" + (HERE / "Replay.lean").read_text())
    project, env = prepare(lean, release, script, generated)
    result = verify.run([lean, *check.transport.FLAGS, script], cwd=project, env=env)
    check.reports(result)
    return {**pins, "transport_sha256": digest(BASE.read_bytes()),
            "script_sha256": digest(script.read_bytes()), "paths": paths(result, base)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reuse", type=Path, metavar="TransportTarget.lean",
                        help="reuse an exact prior script and the local transport replay cache")
    parser.add_argument("--check", action="store_true", help="compare the recorded hashes and paths")
    args = parser.parse_args()
    directory = replay.evidence("extinction-")
    report = run(directory, args.reuse)
    (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    if args.check and report != json.loads((HERE / "saved.json").read_text()):
        raise SystemExit("Saved extinction paths or hashes changed")
    print(f"Reached {len(report['paths'])} saved definitions from {TARGET}.")


if __name__ == "__main__":
    main()
