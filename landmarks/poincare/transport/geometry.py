"""Extend the pinned atlas to connected sum transport and the right unit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "atlas"))

import modules as atlas
from compactness import change, sphere
from smoothing import excerpt

PREFIX = "PoincareTransport."
ENDPOINTS = (PREFIX + "OppositeInvarianceObstruction", PREFIX + "SphereCapFillingIsometry")
MANIFOLD = atlas.TOPOLOGY + "Manifold."
CHART = MANIFOLD + "PartialDiffeomorph.Chart"
DERIVATIVE = "DifferentialGeometry.Analysis.Calculus.RadialMapDerivative"
MATHLIB = "Mathlib.Analysis.InnerProductSpace.Calculus"
REDIRECT = {
    **atlas.REDIRECT,
    DERIVATIVE: PREFIX + "RadialMapDerivative",
    **{MANIFOLD + n: PREFIX + n for n in (
        "PartialDiffeomorph.Chart", "BallChartPalaisTransport", "BallChartScale",
        "BallChartTransport", "InverseFunctionTheorem.Basic", "InverseFunctionTheorem.ContDiffOn",
        "InverseFunctionTheorem.InverseFunction", "OpenEmbedding",
        "SmoothOrientationPartialDiffeomorph", "StereographicChart")},
    **{atlas.SUM + n: PREFIX + n for n in (
        "BallChartTransitionOrientation", "BallChartTransportCenter", "BallChartTransportConnected",
        "FiniteLaws", "OppositeInvariance", "OppositeInvarianceObstruction", "OrientedChartPullback",
        "QuotientTransport", "SphereCapFilling", "SphereCapFillingIsometry", "SphereCapFillingSmooth",
        "SphereCapProfileSmooth", "SphereCapRadialDiffeomorph", "SphereUnitFilling",
        "SphereUnitFilling.Defs", "SumLaws", "TransportDiffeomorphism", "UnitFillingSmooth",
        "UnitLaw")},
}


def rank_one(omega):
    return sphere.transport(omega, "rank_one", ("observe(D(x), D(y), point)",
                            "observe(D(y), D(x), point)"), directory=HERE)


def rank_source(term):
    header = f"module\npublic import {MATHLIB}\n@[expose] public section"
    return change(term, "import Init.Prelude", header) + (HERE / "RankOne.lean").read_text()


def chart(source):
    """The first namespace already lives in the sphere inclusion module."""
    duplicate = excerpt(source, "namespace DifferentialGeometry.Topology.Manifold.PartialDiffeomorph",
                        "namespace DifferentialGeometry.Manifold.PartialDiffeomorph")
    return change(change(source, duplicate, ""), "module\n",
                  "module\npublic import PoincareAtlas.Inclusion\n")


def derivative(source):
    """Replace exactly the private radial derivative injectivity proof."""
    old = excerpt(source, "  intro v w hvw", "theorem isLocalDiffeomorph_radialMap")
    new = "  exact Poincare.Transport.injective_radial hx h0 h1\n\n"
    return change(change(source, old, new), "module\n",
                  "module\npublic import PoincareTransport.RankOne\n")


def sources(release, term):
    result = {PREFIX + "RankOne": rank_source(term)}
    for original, name in REDIRECT.items():
        if original in atlas.REDIRECT:
            continue
        source = (release / atlas.file(original)).read_text()
        for dep, replacement in REDIRECT.items():
            source = source.replace(f"public import {dep}\n", f"public import {replacement}\n")
        if original == CHART:
            source = chart(source)
        if original == DERIVATIVE:
            source = derivative(source)
        result[name] = source
    return result


def presentation(release, previous, generated):
    """Use exactly the release's factor labels and presentation in the full reduction."""
    top = release / "DifferentialGeometry/Topology/ThreeManifold"
    # StandardFactors.Defs now supplies the product abbreviation directly.
    defs = (top / "StandardFactors/Defs.lean").read_text()
    previous = change(previous, "noncomputable " + excerpt(defs, "abbrev SphereTwoTimesCircle", "\n\n"), "")
    # Retain construction of the oriented quotient and its local diffeomorphism.
    # The release's separate fundamental group computations are unnecessary here.
    factors = (top / "StandardFactors.lean").read_text()
    factors = change(factors, "public import DifferentialGeometry.Topology.FundamentalGroup.SphericalQuotient\n", "")
    # A public signature refers to the SphereThree alias from that import.
    sphere_source = (top.parent / "FundamentalGroup/Sphere.lean").read_text()
    alias = excerpt(sphere_source, "noncomputable abbrev SphereThree :=", "\n\n")
    group = "namespace SphericalSpaceFormGroup"
    factors = change(factors, group, alias + "\n\n" + group)
    skipped = excerpt(factors, "noncomputable def fundamentalGroupEquivOfFiber", "def isStandardFactor")
    generated[PREFIX + "StandardFactors"] = change(factors, skipped, "end SphericalSpaceFormGroup\n\n")
    source = (top / "PoincareStandard.lean").read_text()
    generated[PREFIX + "Presentation"] = """module
public import PoincareAtlas.Finite
public import PoincareTransport.StandardFactors
""" + excerpt(source, "@[expose] public section", "theorem isPoincareStandard_connectedSpace") + (
        "end DifferentialGeometry.Topology\n")
    return f"import {PREFIX}Presentation\n" + previous
