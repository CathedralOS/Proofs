"""Append the saved Omega diagram argument to a checked extinction replay."""
import json
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "transport"))

import geometry
from atlas import saved as replay
from compactness import CACHE, OUT, sphere, verify
from extinction import saved as base


def main():
    prior = json.loads((base.HERE / "saved.json").read_text())
    scripts = replay.REPO.glob("receiver/target/extinction-*/ExtinctionTarget.lean")
    previous = next((p.read_text() for p in scripts
                     if base.digest(p.read_bytes()) == prior["script_sha256"]), None)
    if previous is None:
        raise SystemExit("Run python -B landmarks/poincare/extinction/saved.py --check first")
    root = OUT.parent / "cuts"
    root.mkdir(exist_ok=True, parents=True)
    work = Path(tempfile.mkdtemp(dir=root))
    lean, pin, records, programs = replay.recover(work, ("cuts/diagram_injective",))
    if pin != prior["omega"]:
        raise ValueError("The extinction replay used a different Omega revision")
    source = sphere.transport(verify.COMPILER / "target/debug/omega", "diagram_injective",
                              ("commute(x), commute(y)", "commute(y), commute(x)"), directory=HERE)
    saved = replay.restore(source, programs).removeprefix("import Init.Prelude")
    script = work / "CutsTarget.lean"
    script.write_text(previous + "\n" + saved + "\n" + (HERE / "Uncut.lean").read_text())
    project = CACHE / "mathlib4"
    path = verify.run([lean.parent / "lake", "env", "printenv", "LEAN_PATH"], cwd=project).strip()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(base.WORK / "build"), str(OUT / "build"), path]))
    result = verify.run([lean, "-j1", "-DwarningAsError=true", script], cwd=project, env=env)
    base.check.reports(result)
    if replay.reached(result, base.TARGET) != prior["paths"]:
        raise ValueError("Changed extinction proof paths")
    target = "Poincare.from_cuts"
    paths = replay.reached(result, target)
    expected = {name: [target, *path] for name, path in prior["paths"].items()}
    # The histories proof refers directly to Step, shortening the orientation paths.
    for name in ("Transported.seam_sign", "Transported.frame_scale"):
        expected[name] = [target, "Poincare.Extinction.histories", *prior["paths"][name][2:]]
    expected["Transported.diagram_injective"] = [target, "Poincare.Extinction.histories",
        "Poincare.Extinction.step_iff", "Poincare.Extinction.uncut_component",
        "Poincare.Extinction.diagram", "Transported.diagram_injective"]
    if paths != expected:
        raise ValueError(f"Unexpected proof paths {paths}")
    if {"proofs": records, "paths": paths} != json.loads((HERE / "saved.json").read_text()):
        raise ValueError("Changed proof or dependency path for the uncut components")
    (work / "report.json").write_text(json.dumps({"proofs": records, "paths": paths}, indent=2) + "\n")
    print(f"Reached {len(paths)} saved definitions from {target}. Evidence in {work}")


if __name__ == "__main__":
    main()
