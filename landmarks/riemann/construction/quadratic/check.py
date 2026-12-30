"""Instantiate the field data and trace all five endpoints through the saved split proof."""
import hashlib
import os
import subprocess
from pathlib import Path

from baseline import PIN, REPO
from certificate import replace_program
from construction.replay import ADMISSIBLE, MATHLIB, ROOT
from measure import follow_local, local_modules
from module_replay import extract, tools, verify
from reflection.factors.check import translated
from translate import check_omega

HERE = Path(__file__).resolve().parent
UPSTREAM = "Lib/General/NumberTheory/ImaginaryQuadraticField"
PARENTS = ("Background", "Positive", "Analytic", "Systems", "Model", "Averaging", "Stabilizers")


def modules(proof):
    folder = HERE / "sources"
    upstream = subprocess.check_output(
        ["git", "show", f"{PIN}:grh/src/{UPSTREAM}.lean", f"{PIN}:grh/src/{ADMISSIBLE}.lean"], cwd=REPO)
    data = upstream + b"".join((HERE / f"{name}.lean").read_bytes()
                               for name in ("Field", "Split", "Tower", "Discriminant"))
    if hashlib.sha256(data).hexdigest() != (folder / "input.sha256").read_text().strip():
        raise ValueError("Changed quadratic sources or templates")
    output = subprocess.check_output(
        [verify.COMPILER / "target/debug/omega", "run", "build.omg"], input=data, cwd=folder,
        env=dict(os.environ, OMEGA_LIBRARY_ROOT=str(verify.COMPILER / "source/library")))
    if hashlib.sha256(output).hexdigest() != (folder / "output.sha256").read_text().strip():
        raise ValueError("Changed quadratic specialization")
    field, rest = output.decode().split("-- split\n")
    split, rest = rest.split("-- tower\n")
    tower, discr = rest.split("-- discriminant\n")
    before, after = split.split("-- proof\n")
    return {
        "Field": field,
        "Split": before + proof + "\n" + after,
        "Tower": tower,
        "Discriminant": discr,
        "Realize": (HERE / "Realize.lean").read_text(),
    }


def controls(source, work):
    for original, replacement in (
        ("backward(a)", "forward(a)"),
        ("subtract(a, conjugate(a))", "subtract(conjugate(a), a)"),
        ("prime(a, conjugate(a)", "prime(a, a"),
    ):
        if source.count(original) != 1:
            raise ValueError(f"Expected one occurrence of {original}")
        try:
            check_omega(source.replace(original, replacement), work)
        except ValueError as error:
            if "declaration `conjugate_difference`" in str(error) and "TypeMismatch" in str(error):
                continue
            raise
        raise ValueError(f"Accepted changed conjugation evidence: {replacement}")
    print("Omega refused all three changes of conjugation evidence.", flush=True)


def compile_modules(work, lean, sources):
    command = [lean.with_name("lake"), "env", lean, "-j1", "-R", work]
    env = dict(os.environ, LEAN_PATH=str(work))
    logs = []
    for name, source in sources.items():
        path = work / f"{name}.lean"
        path.write_text(source)
        logs.append(verify.run([*command, "-o", path.with_suffix(".olean"), path], cwd=MATHLIB, env=env))
        print(f"Checked {name}.lean", flush=True)
    expected = {"'Transported.conjugate_difference' does not depend on any axioms"}
    for name in ("Quadratic.fields", "Quadratic.range", "Criterion.fromQuadratic"):
        expected.add(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]")
    log = "\n".join(logs)
    if not expected.issubset(log.splitlines()):
        raise ValueError(log)
    challenge = work / "Challenge.lean"
    challenge.write_text((HERE / "Challenge.lean").read_text())
    verify.run([*command, challenge], cwd=MATHLIB, env=env)
    altered = work / "WrongField.lean"
    altered.write_text("""import Realize
open Quadratic NumberField
variable (d q : ℕ) [Fact (d % 4 = 3)] [Fact d.Prime] [NeZero q]
example : rootDiscr (Tower d q) ∈ Set.Icc (1 : ℝ) q := Quadratic.range d q
example (four : 4 ∣ q) : ∃ i : 𝓞 (Tower d q), i * i = -1 ∧ star i = i :=
  imaginary d q four
""")
    refusal = verify.run([*command, altered], cwd=MATHLIB, env=env, expected=(1,))
    if (refusal.count("error:") != 2 or refusal.count("Type mismatch") != 2
            or "range d q" not in refusal or "imaginary d q four" not in refusal):
        raise ValueError(refusal)
    print("Lean refused a missing discriminant factor and a fixed imaginary unit.")


def audit(work, lean, previous, modules, record):
    graph = local_modules(work, lean, (*PARENTS, *modules))
    root = "Criterion.fromQuadratic"
    expected = {"And", "Exists", "Real", "New.Parameters", "Quadratic.fields", "Projection.LocalEstimates",
                "RiemannHypothesis", "RiemannZetaZerosOnLine", "DirichletLNonvanishingRightOfHalf",
                "DirichletLZerosOnLine", "PrimitiveDirichletLZerosOnLine"}
    if set(graph[root]["type_refs"]) != expected:
        raise ValueError("Changed field instantiation or hypotheses")
    bodies = follow_local(graph, root)
    required = {
        *previous["milestones"], previous["root"], "Quadratic.fields", "Quadratic.level_split",
        "Quadratic.principal", "Quadratic.QuadField.split", "Quadratic.QuadField.not_prime",
        "Quadratic.QuadField.residue", "Quadratic.QuadField.absNorm_span_eq_mul_star",
        "Quadratic.imaginary", "Quadratic.range", "Quadratic.conductor_mem_differentIdeal",
        "Transported.conjugate_difference",
    }
    if required - bodies:
        raise ValueError(f"Missing compiled field proofs: {sorted(required - bodies)}")
    terms = sorted(name for name in bodies if name.startswith("Transported."))
    if terms != sorted(previous["omega_translations"] + ["Transported." + n for n in record["definitions"]]):
        raise ValueError("Changed set of saved proof bodies")
    size = len(follow_local(graph, root, full=True))
    print(f"Verified {size} local declarations and {len(terms)} Omega translations from {root}.")
    return {"root": root, "reachable_local_declarations": size, "omega_translations": terms,
            "milestones": sorted(required)}


def replay(work, previous):
    digest = hashlib.sha256((work / "Stabilizers.lean").read_bytes()).hexdigest()
    if previous["root"] != "Criterion.fromStabilizers" or previous["stabilizers_sha256"] != digest:
        raise ValueError("Expected the verified local stabilizer argument")
    lean, _, receiver = tools()
    path = HERE / "conjugate.omg"
    record, proof = extract(lean, receiver, work, path)
    source = path.read_text()
    controls(source, work)
    original = translated(source, work)
    recovered = replace_program(original, *proof)
    if recovered == original:
        raise ValueError("Expected the recovered proof to replace the source")
    sources = modules(recovered)
    compile_modules(work, lean, sources)
    return {**audit(work, lean, previous, sources, record), "stabilizers_sha256": digest,
            "generated_sha256": {n: hashlib.sha256(s.encode()).hexdigest() for n, s in sources.items()},
            "quadratic": {path.relative_to(ROOT).as_posix(): record}}
