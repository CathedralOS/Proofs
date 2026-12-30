"""Replay all Omega definitions in the conditional five-endpoint argument."""
import argparse
import hashlib
import json

import check
from check import HERE, ROOT, verify
from certificate import replace_program
from module_replay import evidence, extract, tools


RIEMANN = HERE.parent
SOURCES = {
    "Background": [
        RIEMANN / "from_strip.omg", RIEMANN / "reflection/primitive.omg",
        RIEMANN / "reflection/factors/product.omg", RIEMANN / "estimate/integer.omg",
        RIEMANN / "estimate/floor.omg", RIEMANN / "estimate/estimate.omg",
        RIEMANN / "tauberian/clipped.omg", HERE / "characters/twist.omg",
    ],
    "Positive": [ROOT / "mathematics/arithmetic/divisibility/remainder.omg", HERE / "criterion.omg"],
    "Analytic": [HERE / "zeros/residue.omg"],
    "Systems": [RIEMANN / "construction/windows.omg", RIEMANN / "inequality/cancel.omg"],
}


def run(work, depth):
    lean, pin, receiver = tools()
    expected = json.loads((HERE / depth.report).read_text())
    records, programs, restored = {}, {}, {}
    for module in expected["source_sha256"]:
        paths = SOURCES[module]
        programs[module] = []
        for path in paths:
            record, proof = extract(lean, receiver, work, path)
            records[path.relative_to(ROOT).as_posix()] = record
            programs[module].append(proof)
    names = sorted("Transported." + name for r in records.values() for name in r["definitions"])
    if names != expected["proof_body_dependencies"][expected["root"]]["omega_translations"]:
        raise ValueError("The saved set differs from the compiled dependencies")

    def restore(name, text):
        if hashlib.sha256(text.encode()).hexdigest() != expected["source_sha256"][name]:
            raise ValueError(f"Changed source translation of {name}")
        for proof in programs.pop(name):
            text = replace_program(text, *proof)
        restored[name] = hashlib.sha256(text.encode()).hexdigest()
        return text

    actual = check.main(work, depth=depth, restore=restore)
    if programs or set(restored) != set(expected["source_sha256"]):
        raise ValueError("Some definitions were never substituted")
    if any(v == expected["source_sha256"][k] for k, v in restored.items()):
        raise ValueError("A compiled module did not change")
    if actual != {**expected, "source_sha256": restored}:
        raise ValueError("Replayed dependencies differ from the source argument")
    return {"omega": pin, "lean": verify.LEAN_COMMIT, "mathlib": expected["mathlib_commit"],
            "grh_commit": expected["grh_commit"], "root": expected["root"],
            "generated_sha256": restored, "proofs": records}


def places(work, report):
    """Extend the verified systems argument with the complete record projection."""
    from construction.check_projection import RECORD, projection

    lean, pin, receiver = tools()
    if report["omega"] != pin:
        raise ValueError("Changed Omega revision")
    path = RECORD / "principal.omg"
    record, proof = extract(lean, receiver, work, path)
    audit = projection(work, systems=True, restore=lambda text: replace_program(text, *proof))
    files = {**report["proofs"], path.relative_to(ROOT).as_posix(): record}
    names = sorted("Transported." + n for r in files.values() for n in r["definitions"])
    if names != audit["omega_translations"]:
        raise ValueError("The projection does not use every saved definition")
    return {**audit, "system_modules_sha256": report["generated_sha256"],
            "model_sha256": hashlib.sha256((work / "Model.lean").read_bytes()).hexdigest(),
            "projection": {path.relative_to(ROOT).as_posix(): record}}


# Each extension takes the checked report produced by its predecessor.
STAGES = {
    "systems": "include the scale and system reductions",
    "places": "also recover the place-sum projection",
    "moments": "derive selection from a moment witness",
    "stabilizers": "derive the second moment from local estimates",
    "quadratic": "construct the quadratic and cyclotomic fields",
    "projectors": "derive near-isometry from the two local factors",
    "divisibility": "derive the index bound from source divisibility and local gauges",
    "covolume": "derive the long-form inequality from determinant heights",
}


def extensions_through(last):
    if last is None:
        return ()
    names = tuple(STAGES)
    return names[1:names.index(last) + 1]


def extend(name, directory, report):
    if name == "places":
        return places(directory, report)
    if name == "quadratic":
        from construction.quadratic import check as quadratic
        return quadratic.replay(directory, report)
    from criterion import covolume, divisibility, moments, projectors, stabilizers
    stages = {"moments": moments, "stabilizers": stabilizers, "projectors": projectors,
              "divisibility": divisibility, "covolume": covolume}
    return stages[name].replay(directory, report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="require the recorded file hashes")
    mode = parser.add_mutually_exclusive_group()
    for name, description in STAGES.items():
        mode.add_argument(f"--{name}", action="store_const", dest="stage", const=name, help=description)
    args = parser.parse_args()
    extensions = extensions_through(args.stage)
    depth = check.Depth.SYSTEMS if args.stage else check.Depth.ANALYTIC
    directory = evidence("analytic-")
    report = run(directory, depth)
    (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    if (args.check or extensions) and report != json.loads((HERE / depth.replay_report).read_text()):
        raise SystemExit("Saved proof hashes changed")

    for name in extensions:
        report = extend(name, directory, report)
        (directory / f"{name}.json").write_text(json.dumps(report, indent=2) + "\n")
        if args.check or name != args.stage:
            if report != json.loads((HERE / "reports" / f"{name}.json").read_text()):
                raise SystemExit(f"Changed {name} replay")
    print("Every translated definition was replaced and reached through the compiled proof bodies.")
