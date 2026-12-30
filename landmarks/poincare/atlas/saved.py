"""Replay every translated Omega definition in the conditional Poincaré proof."""
import argparse
import hashlib
import json
import re

from modules import HERE, ROOT, WORK, atlas, sources
from atlas.check import combine, reports, sums
from compactness import MATHLIB, PROBLEMS, RELEASE, sphere, verify
from certificate import replace_program
from module_replay import ROOT as REPO, evidence, extract, tools

FILES = ("avoid", "retract_unique", "inverse_bound", "action_descends",
         "sums/radial_unique", "atlas/seam_sign")


def run(work):
    lean, pin, receiver = tools()
    records, programs = {}, {}
    for stem in FILES:
        path = HERE.parent / (stem + ".omg")
        record, programs[stem] = extract(lean, receiver, work, path)
        records[path.relative_to(REPO).as_posix()] = record
    _, release, omega, roots, extra, previous = sums.inputs(True, construction=ROOT)
    term = sphere.transport(omega, "seam_sign",
                            ("cancel(det, source, forward,", "cancel(det, target, forward,"),
                            directory=HERE)
    term = replace_program(term, *programs.pop("atlas/seam_sign"))
    for program, rows, saved in programs.values():
        # Explicit Pi binders include the unused arguments of ordinary arrows.
        # Give generated variables anonymous-style names for warningAsError.
        saved = re.sub(r"\bv([0-9]+)\b", r"_v\1", saved)
        # Restore declaration kinds for the Mathlib proposition linter.
        for decl, row in zip(program, rows, strict=True):
            if decl.signature.lean.startswith("theorem "):
                key = f"d{row['index']}"
                saved = re.sub(rf"\bdef {key}\b", f"theorem {key}", saved)
        previous = replace_program(previous, program, rows, saved)
    project, env = atlas(lean, release, term, roots, extra, work=WORK / "replay")
    script = work / "AtlasTarget.lean"
    script.write_text(combine(previous, True) + "\n" + (HERE / "Paths.lean").read_text())
    result = verify.run([lean, "-j1", "-DwarningAsError=true", script], cwd=project, env=env)
    reports(result, True)
    paths = {}
    for line in result.splitlines():
        if line.startswith("Omega path "):
            names = line.removeprefix("Omega path ").split(" -> ")
            if names[0] != "Poincare.from_atlas" or names[-1] in paths:
                raise ValueError(line)
            paths[names[-1]] = names
    expected = {"Transported." + name for r in records.values() for name in r["definitions"]}
    if set(paths) != expected:
        raise ValueError(f"Changed proof-body dependencies: {set(paths) ^ expected}")
    generated = sources(release, term)
    generated["AtlasTarget"] = script.read_text()
    return {"omega": pin, "lean": verify.LEAN_COMMIT, "mathlib": MATHLIB,
            "geometry": RELEASE, "problem": PROBLEMS, "proofs": records,
            "generated_sha256": {k: hashlib.sha256(v.encode()).hexdigest()
                                 for k, v in generated.items()},
            "paths": dict(sorted(paths.items()))}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare the recorded proof paths and hashes")
    args = parser.parse_args()
    directory = evidence("atlas-")
    report = run(directory)
    (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    if args.check and report != json.loads((HERE / "saved.json").read_text()):
        raise SystemExit("Saved proof paths or hashes changed")
    print("Every saved definition was reached through the compiled proof bodies.")
