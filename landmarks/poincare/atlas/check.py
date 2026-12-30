"""Supply the smooth oriented atlas for the pinned connected sum."""
import argparse

from modules import HERE, ROOT, WORK, atlas
from compactness import sphere, verify
from sums import check as sums


def combine(previous, full):
    body = (HERE / "Canonical.lean").read_text()
    if not full:
        body = body.partition("-- FULL RECONSTRUCTION")[0]
    return previous + "\n" + body


def reports(result, full):
    for name in ("frame_scale", "seam_sign"):
        if f"'Transported.{name}' does not depend on any axioms" not in result.splitlines():
            raise RuntimeError(result)
    names = ("seam_positive", "same_orientation_fails", "identity_fails", "canonical", "total_eq", "smooth")
    expected = ["DifferentialGeometry.Topology.smoothConnectedSum", *(f"Poincare.Atlas.{n}" for n in names)]
    if full:
        expected.append("Poincare.from_atlas")
    for name in expected:
        if f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in result.splitlines():
            raise RuntimeError(f"Unexpected Lean report for {name}: {result}")
    sums.reports(result, full)


def inputs(full):
    lean, release, omega, roots, extra, previous = sums.inputs(full, construction=ROOT)
    term = sphere.transport(omega, "seam_sign",
                            ("cancel(det, source, forward,", "cancel(det, target, forward,"),
                            directory=HERE)
    return lean, release, omega, roots, extra, previous, term


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="include smoothing and the MathDB target")
    args = parser.parse_args()
    lean, release, _, roots, extra, previous, term = inputs(args.full)
    project, env = atlas(lean, release, term, roots, extra)
    script = WORK / ("AtlasTarget.lean" if args.full else "Atlas.lean")
    script.write_text(combine(previous, args.full), encoding="utf-8")
    result = verify.run([lean, "-j1", "-DwarningAsError=true", script], cwd=project, env=env)
    reports(result, args.full)


if __name__ == "__main__":
    main()
