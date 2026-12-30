"""Check the conditional backwards induction on the release's finite cut-cap trace."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "transport"))

import geometry
from compactness import OUT, verify
from smoothing import excerpt
from transport import check as transport

ROOTS = ("DifferentialGeometry.Topology.Manifold.Components",
         "DifferentialGeometry.Topology.ThreeManifold.CutCap")


def extend(release, previous):
    source = (release / "DifferentialGeometry/Topology/ThreeManifold/PoincareStandard.lean").read_text()
    control = excerpt(source, "def componentIsPoincareStandard", "end DifferentialGeometry.Topology")
    return "\n".join([*(f"import {name}" for name in ROOTS), previous,
                      "namespace DifferentialGeometry.Topology", "universe u", control,
                      "end DifferentialGeometry.Topology", (HERE / "Components.lean").read_text(),
                      (HERE / "Trace.lean").read_text()])


def main():
    lean, release, omega, roots, extra, previous, sign = transport.canonical.inputs(True)
    project, env, core, _ = transport.build(lean, release, roots + ROOTS, extra, previous, sign,
                                        geometry.rank_one(omega), True)
    script = OUT.parent / "extinction/Extinction.lean"
    script.parent.mkdir(parents=True, exist_ok=True)
    script.write_text(extend(release, core))
    result = verify.run([lean, *transport.FLAGS, script], cwd=project, env=env)
    reports(result)


def reports(result):
    names = ["Extinction." + n for n in ("cap_component", "no_handle", "recognize_sum", "stages", "smooth")]
    for name in [*names, "from_extinction"]:
        if f"'Poincare.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in result.splitlines():
            raise RuntimeError(f"Unexpected Lean report for {name}: {result}")
    transport.reports(result, full=True)


if __name__ == "__main__":
    main()
