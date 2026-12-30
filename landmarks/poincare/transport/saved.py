"""Replay all saved Omega definitions from the three-input presentation theorem."""
import json

from geometry import HERE, atlas, rank_one
from atlas import saved as replay
from certificate import replace_program
from compactness import verify
from transport import check

FILES = (*replay.FILES, "transport/rank_one")


def run(work):
    lean, pin, records, programs = replay.recover(work, FILES)
    sizes = {
        "source_bytes": sum(len((replay.REPO / path).read_text().encode()) for path in records),
        "psi_bytes": sum(record["psi_bytes"] for record in records.values()),
        "saved_lean_bytes": sum(len(text.encode()) for _, _, text in programs.values()),
    }
    _, release, omega, roots, extra, previous, sign = check.canonical.inputs(True)
    sign = replace_program(sign, *programs.pop("atlas/seam_sign"))
    rank = replace_program(rank_one(omega), *programs.pop("transport/rank_one"))
    previous = replay.restore(previous, programs)
    project, env, source, additions = check.build(
        lean, release, roots, extra, previous, sign, rank, True, work=atlas.WORK / "replay")
    script = work / "TransportTarget.lean"
    script.write_text(source + "\n" + (atlas.HERE / "Paths.lean").read_text()
                      + "\n" + (HERE / "Replay.lean").read_text())
    result = verify.run([lean, *check.FLAGS, script], cwd=project, env=env)
    check.reports(result, full=True)
    # A rank-one proof in the environment is not sufficient. The earlier theorem
    # assumes a unit directly, so its compiled proof must still miss that path.
    original = replay.reached(result, "Poincare.from_atlas")
    if original != json.loads((atlas.HERE / "saved.json").read_text())["paths"]:
        raise ValueError("Prior atlas proof paths changed")
    paths = replay.reached(result, "Poincare.from_presentation")
    if set(paths) - set(original) != {"Transported.rank_one"}:
        raise ValueError("Expected the unit proof to add exactly the rank-one argument")
    generated = atlas.sources(release, sign) | additions
    generated["TransportTarget"] = script.read_text()
    report = replay.manifest(pin, records, generated, paths)
    report["sizes"] = sizes
    print(f"Saved {len(paths)} definitions in {sizes['psi_bytes']} Psi bytes.")
    return report


if __name__ == "__main__":
    replay.main(run, HERE, __doc__)
