"""Check finite atlas gluing and smoothing by a PL model."""
import argparse

from compactness import HERE, NONCOMPACT, OUT, build, change, check_reports, reduction, sphere, verify

ROOTS = (NONCOMPACT,
         "DifferentialGeometry.Topology.Manifold.PartialAtlas",
         "DifferentialGeometry.Topology.Manifold.Homeomorph.Transport",
         "DifferentialGeometry.Topology.PiecewiseLinear.Groupoid")
EXTRA = ("Mathlib.Topology.Metrizable.Urysohn", "Mathlib.Topology.MetricSpace.HausdorffDistance",
         "Mathlib.Geometry.Manifold.Instances.Real", "Mathlib.Geometry.Manifold.LocalInvariantProperties")


def excerpt(source, start, stop):
    begin = source.index(start)
    return source[begin:source.index(stop, begin)]


def gluing(release):
    pl = release / "DifferentialGeometry/Topology/PiecewiseLinear"
    manifold = (pl / "Manifold.lean").read_text(encoding="utf-8")
    approximation = (pl / "ApproximationManifold.lean").read_text(encoding="utf-8")
    charts = (pl / "ChartGluing.lean").read_text(encoding="utf-8")
    smoothing = (pl / "PLSmoothingCompact.lean").read_text(encoding="utf-8")
    # Keep chart invariance, the whole open-subtype argument and atlas gluing.
    # Later conjugation and polyhedron results would pull in unrelated modules.
    block = excerpt(charts, "/-", "module")
    block += excerpt(manifold, "open Set Topology", "theorem isPL_symm_of_homeomorph")
    block += excerpt(manifold, "universe u\n\ndef PLApproximationManifold", "section ChartConjugate")
    block += approximation[approximation.index("section Approximation"):] + "\n"
    block += excerpt(charts, "open Set Topology Filter", "end DifferentialGeometry.Topology.PiecewiseLinear")
    block += "open scoped ContDiff\n" + excerpt(smoothing, "def PLSmoothingCompact (", "variable {E F : Type*}")
    block += "end DifferentialGeometry.Topology.PiecewiseLinear\n"
    block = change(block, """        calc dist (f x) x₀ ≤ dist (f x) x + dist x x₀ := dist_triangle _ _ _
          _ < ε := by rw [dist_comm (f x) x]; linarith""",
                   """        have short : dist (f x) x < dist x x₀ := by
          rw [dist_comm]
          exact h1.trans_le ((half_le_self Metric.infDist_nonneg).trans h2)
        exact (Poincare.short_leg short).trans (Poincare.twice_lt hx)""")
    return change(block, """        have h3 : dist (f.symm y) y₀ ≤ dist (f.symm y) y + dist y y₀ := dist_triangle _ _ _
        linarith""", """        exact (Poincare.inverse_estimate h1 h2).trans (Poincare.twice_lt hy)""")


def combine(release, compactness, metric):
    imports = "".join(f"import {m}\n" for m in (*ROOTS[1:], *EXTRA))
    script = (HERE / "Smoothing.lean").read_text(encoding="utf-8")
    script = change(script, "-- INSERT METRIC", change(metric, "import Init.Prelude", ""))
    script = change(script, "-- INSERT GLUING", "section\n" + gluing(release) + "end\n")
    return imports + compactness + "\n" + script


def smoothing():
    lean, release, omega, compactness = reduction()
    metric = sphere.transport(omega, "inverse_bound", ("moved, outside", "moved, triangle(x, y, z)"))
    return lean, release, omega, combine(release, compactness, metric)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true", help="recompile all local Lean dependencies")
    args = parser.parse_args()
    lean, release, _, source = smoothing()
    script = OUT / "Smoothing.lean"
    script.write_text(source, encoding="utf-8")
    project, env = build(lean, release, args.rebuild, roots=ROOTS, mathlib=EXTRA)
    result = verify.run([lean, "-j1", "-DwarningAsError=true", script], cwd=project, env=env)
    check_reports(result, extra_pure=("Transported.distance_lt_double", "Transported.inverse_bound"),
                  extra_classical=("Poincare.inverse_estimate", "Poincare.smoothing_of_PL",
                                   "Poincare.from_PL", "Poincare.from_PLManifold"))


if __name__ == "__main__":
    main()
