"""Compute the fundamental group of the pinned oriented connected sum."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

import classification
from compactness import OUT, build, change, sphere, verify
from smoothing import excerpt

ROOTS = ("DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Defs",
         "DifferentialGeometry.Topology.ThreeManifold.StandardSphere",
         "DifferentialGeometry.Topology.VanKampen.FreeProduct")
EXTRA = ("Mathlib.Analysis.Convex.Contractible",)


def chart_and_attachment(release):
    """Replay chart construction and the antipodal determinant without the round metric."""
    dg = release / "DifferentialGeometry"
    metric = (dg / "Geometry/Metric/Sphere/Round/Metric.lean").read_text()
    chart = (dg / "Topology/Manifold/PartialDiffeomorph/Chart.lean").read_text()
    anti = (dg / "Topology/Manifold/StereographicAntipodal.lean").read_text()
    sums = (dg / "Topology/ThreeManifold/ConnectedSum/Construction.lean").read_text()
    return (excerpt(metric, "noncomputable section", "noncomputable def roundInner") +
            "end Geometry\nend DifferentialGeometry\nend\n" +
            excerpt(anti, "noncomputable section", "theorem stereographicInverse_antipodal") +
            anti[anti.index("end DifferentialGeometry.Topology.Manifold"):] +
            "\nend\n" +
            excerpt(chart, "open scoped Manifold ContDiff", "namespace DifferentialGeometry.Manifold.") +
            excerpt(sums, "open scoped Manifold ContDiff", "theorem exists_manifoldOrientation_of_ballCharts") +
            excerpt(sums, "def orientedBallChart", "theorem boundaryAttachment_symm") +
            "end DifferentialGeometry.Topology\nend\n")


def combine(release, previous, radial, full, *, construction=None):
    imports = "".join(f"import {m}\n" for m in (*ROOTS, *EXTRA))
    if construction is not None:
        imports += f"import {construction}\n"
    parts = [imports, previous, change(radial, "import Init.Prelude", "")]
    if construction is None:
        parts.append(chart_and_attachment(release))
    for name in ("OpenCover", "Annulus", "Collar", "Quotient", "Oriented"):
        source = (HERE / f"{name}.lean").read_text()
        parts.append(source if full else source.partition("-- FULL RECONSTRUCTION")[0])
    return "\n".join(parts)


def reports(result, full):
    for name in ("match_radius", "radial_unique"):
        if f"'Transported.{name}' does not depend on any axioms" not in result.splitlines():
            raise RuntimeError(result)
    imports = ("DifferentialGeometry.Topology.orientedBallChart",
               "DifferentialGeometry.Topology.boundaryAttachment")
    local = ("Neck.zero_scale", "Neck.missed_seam", "Neck.remove_ball", "Neck.bridge",
             "Neck.quotient_free", "Gluing.binary", "Gluing.smooth")
    if full:
        local += ("from_gluing",)
    for name in (*imports, *(f"Poincare.{n}" for n in local)):
        report = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if report not in result.splitlines():
            raise RuntimeError(f"Unexpected Lean report for {name}: {result}")
    classification.reports(result, full)


def inputs(full, *, construction=None):
    lean, release, omega, roots, extra, previous = classification.inputs(full)
    radial = sphere.transport(omega, "radial_unique",
                              ("measure(scale(r, x), scale(s, y), point)",
                               "measure(scale(s, y), scale(r, x), point)"), directory=HERE)
    source = combine(release, previous, radial, full, construction=construction)
    return lean, release, omega, roots + ROOTS, extra + EXTRA, source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="include smoothing and the MathDB target")
    args = parser.parse_args()
    lean, release, _, roots, extra, source = inputs(args.full)
    script = OUT / ("OrientedTarget.lean" if args.full else "Oriented.lean")
    script.write_text(source, encoding="utf-8")
    project, env = build(lean, release, False, roots=roots, mathlib=extra)
    result = verify.run([lean, "-j1", "-DwarningAsError=true", script], cwd=project, env=env)
    reports(result, args.full)


if __name__ == "__main__":
    main()
