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


GLUING = HERE / "gluing"


def chart_input(release):
    folder = release / "DifferentialGeometry/Topology/PiecewiseLinear"
    spans = (GLUING / "ranges").read_text().splitlines()
    chunks = []
    for name, first, last in map(str.split, spans):
        lines = (folder / f"{name}.lean").read_bytes().splitlines(keepends=True)
        chunks.extend(lines[int(first) - 1:int(last)])
    return b"".join(chunks)


def combine(release, compactness, metric, omega):
    imports = "".join(f"import {m}\n" for m in (*ROOTS[1:], *EXTRA))
    script = (HERE / "Smoothing.lean").read_text(encoding="utf-8")
    script = change(script, "-- INSERT METRIC", change(metric, "import Init.Prelude", ""))
    gluing = sphere.checked_source(omega, GLUING, chart_input(release))
    script = change(script, "-- INSERT GLUING", "section\n" + gluing + "end\n")
    return imports + compactness + "\n" + script


def smoothing():
    lean, release, omega, compactness = reduction()
    metric = sphere.transport(omega, "inverse_bound", ("moved, outside", "moved, triangle(x, y, z)"))
    return lean, release, omega, combine(release, compactness, metric, omega)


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
