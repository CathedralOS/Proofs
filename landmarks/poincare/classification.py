"""Check the fundamental-group argument for smooth three-manifold factors."""
import argparse

from compactness import (CACHE, HERE, MATHLIB, OUT, RELEASE, TOOLCHAIN, UPSTREAM, build,
                         change, checkout, sphere, verify)
import smoothing
from smoothing import excerpt

ROOTS = ("DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv",
         "DifferentialGeometry.Topology.Sphere.SphereSimplyConnected")
EXTRA = ("Mathlib.GroupTheory.Coprod.Basic", "Mathlib.GroupTheory.CoprodI",
         "Mathlib.Topology.Covering.FundamentalGroupCircle",
         "Mathlib.Analysis.SpecialFunctions.Complex.Circle", "Mathlib.Geometry.Manifold.LocalDiffeomorph")


def classification(release, term, full):
    top = release / "DifferentialGeometry/Topology"
    retract = (top / "FundamentalGroup/Retraction.lean").read_text()
    sphere_source = (top / "FundamentalGroup/Sphere.lean").read_text()
    factors = (top / "ThreeManifold/StandardFactors/Defs.lean").read_text()
    free = (top / "Algebra/Group/FreeProduct.lean").read_text()
    finite = (top / "ThreeManifold/ConnectedSum/FiniteFundamentalGroup.lean").read_text()
    snippets = excerpt(retract, "/-", "module") + "universe u v\n"
    snippets += excerpt(free, "theorem coprodI_subsingleton_iff", "universe w x")
    snippets += excerpt(finite, "noncomputable def coprodIFinConsEquivCoprod", "end DifferentialGeometry.")
    snippets += excerpt(retract, "theorem fundamentalGroup_mapOfEq_leftInverse",
                        "theorem injective_fundamentalGroup_map")
    snippets += excerpt(sphere_source, "noncomputable def circleSphereOneHomeomorph",
                        "private noncomputable def fundamentalGroupSphereOne")
    snippets += "noncomputable " + excerpt(factors, "abbrev SphereTwoTimesCircle", "\n\n")
    source, endpoint = (HERE / "Classification.lean").read_text().split("-- FULL RECONSTRUCTION")
    if full:
        source += endpoint
    source = change(source, "-- INSERT ACTION", change(term, "import Init.Prelude", ""))
    return change(source, "-- INSERT UPSTREAM", snippets)


def combine(release, action, previous=None):
    imports = "".join(f"import {m}\n" for m in (*ROOTS, *EXTRA))
    prefix = previous if previous is not None else (HERE / "Reductions.lean").read_text()
    return imports + prefix + "\n" + classification(release, action, previous is not None)


def reports(output, full):
    pure = ("Transported.quotient_one", "Transported.action_descends")
    classical = ("Poincare.same_action", "Poincare.injective_cover", "Poincare.not_product",
                 "Poincare.sphere_of_local_diffeomorph", "Poincare.Sums.summand",
                 "Poincare.Sums.classify", "Poincare.Sums.smooth_of_binary")
    if full:
        smoothing.check_reports(output,
            extra_pure=(*pure, "Transported.distance_lt_double", "Transported.inverse_bound"),
            extra_classical=(*classical, "Poincare.inverse_estimate", "Poincare.smoothing_of_PL",
                             "Poincare.from_PLManifold", "Poincare.from_reconstruction"))
    else:
        for name in pure + classical:
            report = ("does not depend on any axioms" if name in pure else
                      "depends on axioms: [propext, Classical.choice, Quot.sound]")
            if f"'{name}' {report}" not in output.splitlines():
                raise RuntimeError(output)
        print(output.strip())


def inputs(full):
    OUT.mkdir(parents=True, exist_ok=True)
    roots, extra = ROOTS, EXTRA
    if full:
        lean, release, omega, previous = smoothing.smoothing()
        roots += smoothing.ROOTS
        extra += smoothing.EXTRA
    else:
        lean, _ = verify.lean_toolchain()
        release = checkout(UPSTREAM, RELEASE, fetch=True, path=CACHE / "differential-geometry-4.36",
                           mathlib=MATHLIB, toolchain=TOOLCHAIN)
        omega, previous = verify.prepare_compiler(), None
    action = sphere.transport(omega, "action_descends",
                              ("fixed(quotient(g, h), act(h, x)", "fixed(quotient(h, g), act(h, x)"))
    return lean, release, omega, roots, extra, combine(release, action, previous)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="include smoothing and the MathDB target")
    args = parser.parse_args()
    lean, release, _, roots, extra, source = inputs(args.full)
    script = OUT / ("Reconstruction.lean" if args.full else "Classification.lean")
    script.write_text(source, encoding="utf-8")
    project, env = build(lean, release, False, roots=roots, mathlib=extra)
    output = verify.run([lean, "-j1", "-DwarningAsError=true", script], cwd=project, env=env)
    reports(output, args.full)


if __name__ == "__main__":
    main()
