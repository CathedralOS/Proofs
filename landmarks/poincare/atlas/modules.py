"""Build the pinned seam atlas while keeping the round metric out of the import graph."""
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from compactness import FLAGS, OUT, build, change, fingerprint, verify
from inventory import read_headers
from smoothing import excerpt

WORK = OUT.parent / "atlas"
SOURCE = WORK / "src"
CACHE = WORK / "build"
GEOMETRY = "DifferentialGeometry.Geometry.Metric.Sphere."
TOPOLOGY = "DifferentialGeometry.Topology."
SUM = TOPOLOGY + "ThreeManifold.ConnectedSum."
ATLAS = "PoincareAtlas."
ROOT = ATLAS + "Finite"
REDIRECT = {
    GEOMETRY + "Round.Metric": ATLAS + "Inclusion",
    GEOMETRY + "Round.Intrinsic": ATLAS + "Inclusion",
    GEOMETRY + "RadialReflection": ATLAS + "RadialReflection",
    TOPOLOGY + "Manifold.StereographicAntipodal": ATLAS + "StereographicAntipodal",
    **{SUM + n: ATLAS + n for n in (
        "SeamCollar", "SeamChart", "SmoothStructure", "LocalDiffeomorphism",
        "OrientationPrelude", "SeamOrientation", "SeamTransition", "Reduction",
        "OrientationTopology", "SeamOrientationAtlas", "Construction", "Finite")},
}


def file(name):
    return Path(*name.split(".")).with_suffix(".lean")


def inclusion(release):
    """Keep the sphere inclusion derivative, its orthogonality and the extended chart."""
    metric = (release / file(GEOMETRY + "Round.Metric")).read_text()
    intrinsic = (release / file(GEOMETRY + "Round.Intrinsic")).read_text()
    chart = (release / file(TOPOLOGY + "Manifold.PartialDiffeomorph.Chart")).read_text()
    return ("""module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

@[expose] public section
""" + excerpt(metric, "noncomputable section", "noncomputable def roundInner")
        + excerpt(intrinsic, "theorem dIncl_orth", "attribute [-instance]")
        + "end Geometry\nend DifferentialGeometry\nend\n"
        + excerpt(chart, "open scoped Manifold ContDiff", "namespace DifferentialGeometry.Manifold."))


def determinant(proof):
    return (change(proof, "import Init.Prelude", """module
public import Mathlib.Analysis.InnerProductSpace.Calculus
@[expose] public section""") + (HERE / "Determinant.lean").read_text())


def transport_sign(source):
    """Retain the derivative and both frames. Replace the real sign calculation."""
    old = excerpt(source, "  have hcpos : 0 < (2 - ‖y‖)", "theorem det_fderiv_shellReflect_pos")
    new = """  exact Poincare.Atlas.seam_positive h2r hrpos
    (show 0 < stdBasis.det xframe from hxdet.symm ▸ hpos)
    (show stdBasis.det rframe < 0 from hrdet.symm ▸ hneg) hkey

"""
    return change(source, old, new).replace("module\n", "module\npublic import PoincareAtlas.Determinant\n", 1)


def sources(release, proof):
    """Redirect import lines. The radial determinant has one transported proof step."""
    result = {ATLAS + "Inclusion": inclusion(release), ATLAS + "Determinant": determinant(proof)}
    for original, name in REDIRECT.items():
        if name == ATLAS + "Inclusion":
            continue
        source = (release / file(original)).read_text()
        for dep, replace in REDIRECT.items():
            source = source.replace(f"public import {dep}\n", f"public import {replace}\n")
        result[name] = transport_sign(source) if name == ATLAS + "RadialReflection" else source
    return result


def write_sources(release, proof, source=SOURCE, *, additions=None):
    generated = sources(release, proof)
    if additions:
        if generated.keys() & additions.keys():
            raise ValueError("An additional module would replace the checked atlas")
        generated.update(additions)
    for name, text in generated.items():
        target = source / file(name)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text, encoding="utf-8")
    return generated


def compile_atlas(lean, project, env, generated, graph, source=SOURCE, cache=CACHE, *, endpoints=(ROOT,)):
    """Cache the complete files and include all generated predecessor texts in the key."""
    deps = {m: sorted(set(generated).intersection(ds)) for m, ds in graph.items()}
    order = tuple(TopologicalSorter(deps).static_order())
    if set(generated) - {d for ds in deps.values() for d in ds} != set(endpoints):
        raise RuntimeError("Incomplete connected sum atlas")
    env["LEAN_PATH"] = str(cache) + os.pathsep + env["LEAN_PATH"]
    keys = {}
    for i, name in enumerate(order, 1):
        key = hashlib.sha256(generated[name].encode())
        for dep in deps[name]:
            key.update(keys[dep])
        keys[name] = key.digest()
        target = (cache / file(name)).with_suffix(".olean")
        stamp = target.with_suffix(".sha256")
        if stamp.exists():
            try:
                if stamp.read_text() == key.hexdigest() + fingerprint(target):
                    continue
            except FileNotFoundError:
                pass
        print(f"Building {i}/{len(order)} {name}", flush=True)
        target.parent.mkdir(parents=True, exist_ok=True)
        stamp.unlink(missing_ok=True)
        verify.run([lean, *FLAGS, "-R", source, "-o", target, source / file(name)],
                   cwd=project, env=env)
        stamp.write_text(key.hexdigest() + fingerprint(target))
    print(f"Ready: {len(order)} local atlas modules", flush=True)


def atlas(lean, release, proof, roots=(), extra=(), *, work=WORK, additions=None, endpoints=(ROOT,)):
    source, cache = work / "src", work / "build"
    generated = write_sources(release, proof, source, additions=additions)
    graph = read_headers(source, lean, [str(file(n)) for n in generated])
    imports = {d for ds in graph.values() for d in ds} - set(generated)
    upstream = {d for d in imports if d.startswith("DifferentialGeometry.")}
    if upstream.intersection(REDIRECT):
        raise RuntimeError("An original import would bypass the checked atlas")
    leaves = imports - upstream - {"Init"}
    project, env = build(lean, release, False, roots=sorted(upstream.union(roots)),
                         mathlib=sorted(leaves.union(extra)))
    compile_atlas(lean, project, env, generated, graph, source, cache, endpoints=endpoints)
    return project, env
