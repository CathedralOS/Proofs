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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="require the recorded file hashes")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--moments", action="store_true", help="derive selection from a moment witness")
    mode.add_argument("--places", action="store_true", help="also recover the place-sum projection")
    mode.add_argument("--systems", action="store_true", help="include the scale and system reductions")
    args = parser.parse_args()
    projection = args.places or args.moments
    depth = check.Depth.SYSTEMS if args.systems or projection else check.Depth.ANALYTIC
    target = HERE / depth.replay_report
    directory = evidence("analytic-")
    report = run(directory, depth)
    (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    if (args.check or projection) and report != json.loads(target.read_text()):
        raise SystemExit("Saved proof hashes changed")
    if projection:
        extension = places(directory, report)
        (directory / "places.json").write_text(json.dumps(extension, indent=2) + "\n")
        if (args.check or args.moments) and extension != json.loads((HERE / "reports/places.json").read_text()):
            raise SystemExit("Changed place-sum projection")
    if args.moments:
        from criterion import moments
        final = moments.replay(directory, extension)
        (directory / "moments.json").write_text(json.dumps(final, indent=2) + "\n")
        if args.check and final != json.loads((HERE / "reports/moments.json").read_text()):
            raise SystemExit("Changed moment argument")
    print("Every translated definition was replaced and reached through the compiled proof bodies.")
