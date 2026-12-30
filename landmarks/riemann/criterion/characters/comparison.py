"""Measure the two real-at-one proofs using one shared weighted L-series identity."""
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from characters.check import HERE, ROOT, challenge, lines
from dependent import parse_omega, render
from baseline import PIN

sys.path.insert(0, str(ROOT / "tools/dependencies"))
from measure import count, compile_graph, verify


def integral(transport):
    prime = "New/Reduction/Zeros/PrimeError"
    entire = "Lib/Analytic/EntireLFunction"
    return "\n\n".join([
        "import Mathlib.Probability.Moments.ComplexMGF",
        "import Mathlib.NumberTheory.LSeries.SumCoeff",
        "import Mathlib.Analysis.SpecialFunctions.Complex.Analytic",
        "import Mathlib.MeasureTheory.Integral.IntegralEqImproper",
        "import Mathlib.MeasureTheory.Function.Floor",
        challenge(transport),
        "noncomputable section\nnamespace New\nopen scoped Classical",
        "section Laplace\nopen Set Complex MeasureTheory Nat ProbabilityTheory Real",
        "variable {E : ℝ → ℝ} {s : ℂ}",
        lines(entire, 89, 119),
        "end Laplace",
        lines(prime, 34, 35),
        lines(prime, 39, 39),
        lines(prime, 68, 93),
        lines(prime, 123, 145),
        lines(prime, 194, 194),
        lines(prime, 225, 258),
        lines(prime, 291, 328),
        "end New\nend",
    ])


def source():
    program = parse_omega((HERE / "twist.omg").read_text())
    transport = render(program, True).removeprefix("import Init.Prelude\n")
    prime = "New/Reduction/Zeros/PrimeError"
    return "\n\n".join([
        integral(transport),
        "namespace New.Reference\nopen scoped Classical",
        lines(prime, 34, 35),
        "variable {d : ℕ} [Fact d.Prime] {q : ℕ} [NeZero q]",
        lines(prime, 335, 354),
        "end New.Reference",
        """open Lean in
run_cmd do
  unless (← getConstInfo ``New.ofReal_re_logDerivMean_one).type ==
         (← getConstInfo ``New.Reference.ofReal_re_logDerivMean_one).type do
    throwError "The endpoint types differ"
""",
        "#print axioms New.integral_primeRemainder",
        "#print axioms New.Reference.ofReal_re_logDerivMean_one",
        "#print axioms New.ofReal_re_logDerivMean_one",
    ])


REFERENCE = "New.Reference.ofReal_re_logDerivMean_one"
DIRECT = "New.ofReal_re_logDerivMean_one"
TRANSFORM = "New.integral_primeRemainder"


def compare():
    text = source().encode()
    roots = [REFERENCE, DIRECT]
    required = [f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in roots + [TRANSFORM]]
    graph = compile_graph(text, roots, mathlib=True, local=True, required_reports=required)

    def reachable(root, *, proof_only=False):
        todo, seen = [root], set()
        while todo:
            name = todo.pop()
            if name in seen or name not in graph:
                continue
            seen.add(name)
            row = graph[name]
            if row["kind"] == "axiom":
                raise ValueError(f"Unexpected local axiom: {name}")
            todo.extend(row["body_refs"])
            if not proof_only:
                todo.extend(row["type_refs"] + row["structure_refs"])
        return seen

    shared = {"New.LSeries_lambdaKResidueClass_eq_add_logDerivMean",
              "New.analyticAt_logDerivMean_of_one_le_re", "Transported.weighted_contrast",
              "Transported.negative_value", "Transported.exclude_fixed"}
    path = {TRANSFORM, "New.LSeries_lambdaKResidueClass", "New.abs_lambdaKSum_exp_le",
            "New.laplace_pow", "New.integrableOn_laplace_of_abs_le"}
    for name in roots:
        expected = shared | (path if name == REFERENCE else set())
        missing = expected - reachable(name, proof_only=True)
        if missing:
            raise ValueError(f"Missing proof dependencies of {name}: {missing}")
    left, right = (reachable(name) for name in roots)
    transform = reachable(TRANSFORM)
    if not transform <= left or TRANSFORM not in transform:
        raise ValueError("Missing shared transform in the reference")
    if path.intersection(right):
        raise ValueError("The direct proof uses the transform argument")
    return {
        "grh_commit": PIN,
        "lean_commit": verify.LEAN_COMMIT,
        "mathlib_commit": (ROOT / "mathlib-revision").read_text().strip(),
        "source_sha256": hashlib.sha256(text).hexdigest(),
        "common": count(graph, left & right),
        "transform": count(graph, transform),
        "proofs": {
            name: {"root": count(graph, {name}), "closure": count(graph, deps),
                   "with_transform": count(graph, deps | transform),
                   "exclusive": sorted(deps - (left & right))}
            for name, deps in zip(roots, (left, right))
        },
    }


if __name__ == "__main__":
    print(json.dumps(compare(), indent=2))
