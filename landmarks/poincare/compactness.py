"""Check the homotopy-sphere compactness argument and the exact MathDB reduction."""
import argparse
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
from urllib.request import urlopen

from check import HERE, change, verify
from inventory import ADAPTER, CACHE, REVISIONS, ROOT, UPSTREAM, checkout, imports, reachable
import sphere

OUT = ROOT / ".out/poincare/homology"
RELEASE = "260d78bde1734eea2c25ed8b015c254d680f481f"  # v1.0.0
MATHLIB = (ROOT / "mathlib-revision").read_text().strip()
TOOLCHAIN = (ROOT / "lean-toolchain").read_text().strip()
NONCOMPACT = "DifferentialGeometry.Topology.Homology.Local.Noncompact"
PROBLEMS = "924bd70ab97fcf6f1eda41dac7ee1be7e0bc8bda"
FLAGS = ("-j1", "-DautoImplicit=false", "-DmaxSynthPendingDepth=3")


def frozen_file(name, remote, sha):
    path = OUT / name
    if path.exists():
        data = path.read_bytes()
    else:
        url = f"https://raw.githubusercontent.com/mathdb-lean/problems/{PROBLEMS}/{remote}"
        with urlopen(url, timeout=60) as stream:
            data = stream.read()
    if hashlib.sha256(data).hexdigest() != sha:
        raise RuntimeError(f"Unexpected contents of {name}")
    if not path.exists():
        path.write_bytes(data)
    return data.decode("utf-8")


def frozen_target():
    source = frozen_file("Frozen.lean",
        "problems/formal-conjectures/316224/YPoincare_poincare_conjecture.lean",
        "9609b79bd21353e74225bf0e87777ec0a5da6ba3448846fd0ee07b531a596d91")
    euclidean = frozen_file("Euclidean.lean", "MathDBMathlib/Geometry/Euclidean.lean",
        "c3c0615b00271717acd12d0b294e54bd7b1b8b5b3d63b482d3822d0bdb923ed8")
    # The sphere proof imports all other required mathlib definitions.
    notation, = (line for line in euclidean.splitlines() if line.startswith("scoped["))
    return "section\n" + change(source, "import MathDBUtil", notation) + "\nend\n"


def theorem(source, name):
    marker = f"theorem {name} "
    if source.count(marker) != 1:
        raise RuntimeError(f"Expected exactly one theorem named {name}")
    return marker + source.split(marker)[1].split("\n\n")[0]


def homology(adapter, release):
    file = Path(*NONCOMPACT.split(".")).with_suffix(".lean")
    name = "compactSpace_of_homotopyEquiv_sphere_of_one_le"
    proof = theorem((adapter / file).read_text(encoding="utf-8"), name)
    proof = change(proof, "(unitSphere n)", "(Spheres.unitSphere n)")
    proof = proof.replace("Sphere.", "Spheres.")
    if proof != theorem((release / file).read_text(encoding="utf-8"), name):
        raise RuntimeError("Compactness proofs differ beyond the namespace change")
    # Replace IsZero.of_iso by the two applications of Omega's retract lemma.
    proof = change(proof, name, "compactViaOmega")
    proof = change(proof, "((isZero_singularHomology", "(Poincare.zero_of_iso (isZero_singularHomology")
    return change(proof, "hM).of_iso", "hM)")


def assemble(adapter, release, avoid, retract):
    source = (adapter / sphere.REFERENCE).read_text(encoding="utf-8")
    name = "simplyConnectedSpace_sphere_of_two_le"
    geometric = theorem(sphere.specialize(source, ""), name)
    reductions = (HERE / "Reductions.lean").read_text(encoding="utf-8")
    inputs = "\n".join(line for line in (avoid + retract + reductions).splitlines()
                       if not line.startswith("import "))
    check = (HERE / "Compactness.lean").read_text(encoding="utf-8")
    check = change(check, "-- INSERT INPUTS", inputs + "\n" + frozen_target())
    check = change(check, "-- INSERT SPHERE", change(geometric, name, "sphereViaOmega"))
    return change(check, "-- INSERT COMPACTNESS", homology(adapter, release))


def fingerprint(target):
    # Cache only the outputs of successful local builds, including Lean's sidecars.
    digest = hashlib.sha256(repr((RELEASE, MATHLIB, verify.LEAN_COMMIT, FLAGS)).encode())
    for suffix in (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"):
        digest.update(hashlib.sha256(target.with_suffix(suffix).read_bytes()).digest())
    return digest.hexdigest()


def build(lean, release, rebuild, *, roots=(NONCOMPACT,), mathlib=()):
    graph = imports(release, lean, roots)
    local, external = set(), set(mathlib)
    for root in roots:
        modules, leaves = reachable(graph, root)
        local.update(modules)
        external.update(leaves)
    deps = {m: sorted(local.intersection(ds)) for m, ds in graph.items() if m in local}
    project, lake, env = verify.prepare_mathlib(lean, external - {"Init"})
    out = OUT / "build"
    path = verify.run([lake, "env", "printenv", "LEAN_PATH"], cwd=project, env=env).strip()
    env["LEAN_PATH"] = str(out) + os.pathsep + path
    for i, name in enumerate(TopologicalSorter(deps).static_order(), 1):
        file = Path(*name.split("."))
        target = (out / file).with_suffix(".olean")
        stamp = target.with_suffix(".sha256")
        if not rebuild and stamp.exists():
            try:
                if stamp.read_text() == fingerprint(target):
                    continue
            except FileNotFoundError:
                pass
        print(f"Building {i}/{len(local)} {name}", flush=True)
        target.parent.mkdir(parents=True, exist_ok=True)
        stamp.unlink(missing_ok=True)
        verify.run([lean, *FLAGS, "-R", release, "-o", target, release / file.with_suffix(".lean")],
                   cwd=project, env=env)
        stamp.write_text(fingerprint(target))
    print(f"Ready: {len(local)} modules from {RELEASE}", flush=True)
    return project, env


def check_reports(result, *, extra_pure=(), extra_classical=()):
    expected = {
        "does not depend on any axioms": ("Transported.avoid", "Transported.retract_unique",
            "Poincare.unique_of_retract", *extra_pure),
        "depends on axioms: [propext, Quot.sound]": ("Poincare.zero_of_iso",),
        "depends on axioms: [propext, Classical.choice, Quot.sound]": ("Poincare.sphere", "Poincare.target",
            "Poincare.compact", "Poincare.from_topological", "Poincare.from_smooth", *extra_classical),
    }
    for report, names in expected.items():
        for name in names:
            if f"'{name}' {report}" not in result.splitlines():
                raise RuntimeError(f"Unexpected Lean report for {name}: {result}")
    print(result.strip())


def check_proof(lean, project, env, script):
    args = [lean, "-j1", "-DwarningAsError=true"]
    check_reports(verify.run([*args, script], cwd=project, env=env))
    # A valid alternative proof should fail only the proof-body dependency check.
    bypass = OUT / "Bypass.lean"
    bypass.write_text(change(script.read_text(encoding="utf-8"),
                             "Poincare.zero_of_iso (isZero_singularHomology",
                             "CategoryTheory.Limits.IsZero.of_iso (isZero_singularHomology"),
                      encoding="utf-8")
    result = verify.run([*args, bypass], cwd=project, env=env, expected=(1,))
    if result.count("error:") != 1 or ".compactViaOmega no longer uses Poincare.zero_of_iso" not in result:
        raise RuntimeError(result)
    print("Lean detected substitution of Mathlib's zero-object proof.")


def reduction():
    OUT.mkdir(parents=True, exist_ok=True)
    lean, _ = verify.lean_toolchain()
    adapter = checkout(ADAPTER, REVISIONS[ADAPTER], fetch=True)
    release = checkout(UPSTREAM, RELEASE, fetch=True, path=CACHE / "differential-geometry-4.36",
                       mathlib=MATHLIB, toolchain=TOOLCHAIN)
    omega = verify.prepare_compiler()
    avoid = sphere.transport(omega)
    retract = sphere.transport(omega, "retract_unique", ("lift(x, test, initial)", "initial"))
    return lean, release, omega, assemble(adapter, release, avoid, retract)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true", help="recompile all local Lean dependencies")
    args = parser.parse_args()
    lean, release, _, source = reduction()
    script = OUT / "Compactness.lean"
    script.write_text(source, encoding="utf-8")
    project, env = build(lean, release, args.rebuild)
    check_proof(lean, project, env, script)


if __name__ == "__main__":
    main()
