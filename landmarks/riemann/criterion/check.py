"""Check the two analytic premises imply the primitive bound and all five endpoints."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from inputs import HERE, MATHLIB, ROOT, inputs

sys.path[:0] = [str(ROOT / "tools/correspondence"), str(ROOT / "tools/dependencies"), str(ROOT)]
from baseline import sources
from estimate.premises import premises
from dependent import parse_lean, parse_omega, render
from landmarks import challenge_source
from measure import graph_from_lines
from translate import check_omega, pinned_tools
import verify


def change(text, before, after):
    if text.count(before) != 1:
        raise ValueError(f"Expected one occurrence of {before!r}")
    return text.replace(before, after)


def translated(source, work):
    program = parse_omega(source)
    lean = render(program, True)
    inverse = parse_lean(lean, [d.signature for d in program])
    omega = render(inverse, False)
    if inverse != program or parse_omega(omega) != program:
        raise ValueError("Transport changed the proof")
    check_omega(source, work)
    check_omega(omega, work)
    return lean.removeprefix("import Init.Prelude\n")


def background(work):
    # Include the existing chain ending at the exact pinned endpoints.
    riemann = HERE.parent
    reflection = riemann / "reflection"
    strip = translated((riemann / "from_strip.omg").read_text(), work)
    primitive = translated((reflection / "primitive.omg").read_text(), work)
    header, body = (reflection / "Primitive.lean").read_text().split("\n", 1)
    reference = challenge_source("strip", strip)
    if not reference.startswith(header + "\n"):
        raise ValueError("The zeta and reflection proofs require different imports")
    statements = sources("grh")["Statements"].decode().removeprefix("import Mathlib\n")
    estimate = riemann / "estimate"
    floor = translated((estimate / "floor.omg").read_text(), work)
    interpolation = translated((estimate / "estimate.omg").read_text(), work)
    return "\n".join([inputs(), premises(), floor, (estimate / "Floor.lean").read_text(),
                       interpolation, (estimate / "Estimate.lean").read_text(),
                       reference.removeprefix(header), primitive, body, statements,
                       (riemann / "Endpoints.lean").read_text(),
                       (reflection / "Equivalence.lean").read_text()])


def omega_controls(source, work):
    for name, before, after in (
        ("change_exponent", "transport(bound(d), estimate(d, congruent))", "estimate(d, congruent)"),
        ("exclude_zero", "lift(off_pole(below), zero)", "zero"),
    ):
        try:
            check_omega(change(source, before, after), work)
        except ValueError as exc:
            if f"declaration `{name}`" in str(exc) and "TypeMismatch" in str(exc):
                continue
            raise
        raise RuntimeError(f"Omega accepted the mutation of {name}")
    print("Omega refused omitting exponent transport or lifting the zero.")


def check_dependencies(work, lean):
    """Check both types and bodies up to the boundary of the imported Mathlib modules."""
    graph = {}
    for module in ("Background", "Positive"):
        raw = verify.run([lean, "-j1", "--run", ROOT / "tools/dependencies/Closure.lean",
                          work, module, "--local"])
        graph.update(graph_from_lines(raw))
    todo, reached = ["Criterion.fromInteger"], set()
    while todo:
        name = todo.pop()
        if name not in graph or name in reached:
            continue
        reached.add(name)
        row = graph[name]
        if row["kind"] == "axiom":
            raise RuntimeError(f"Unexpected local axiom {name}")
        todo.extend(row["type_refs"] + row["body_refs"] + row["structure_refs"])
    required = {"New.IntegerEstimate", "New.FloorDifference", "Estimate.oneSided",
                "Estimate.floorDifference", "Estimate.floorSix", "Transported.floor_loss",
                "Estimate.evenClass", "Transported.interpolate", "Criterion.endpoints",
                "New.OneSided", "New.ZeroCriterion", "New.primeRemainder", "New.logDerivMean",
                "New.lambdaKResidueClass", "New.quadTwist", "Criterion.primitive", "OmegaProofs.oddSquare",
                "Transported.common_divides_remainder", "Criterion.common_divides_remainder",
                "Transported.change_exponent", "Transported.exclude_zero", "Transported.reflect_zero",
                "Transported.from_strip", "Transported.right_of_half", "Transported.primitive_strip"}
    if required - reached:
        raise RuntimeError(f"Missing compiled dependencies: {sorted(required - reached)}")
    print(f"Checked {len(reached)} local declarations reachable from Criterion.fromInteger.")


def main(work):
    lean = pinned_tools()
    verify.lean_toolchain()
    if verify.run(["git", "rev-parse", "HEAD"], cwd=MATHLIB).strip() != (ROOT / "mathlib-revision").read_text().strip():
        raise ValueError("Expected the pinned Mathlib checkout")
    env = dict(os.environ, LEAN_PATH=str(work))

    def compile_lean(name, text, *, build=False, refusal=()):
        path = work / f"{name}.lean"
        path.write_text(text)
        out = ["-o", path.with_suffix(".olean")] if build else []
        result = verify.run([lean.with_name("lake"), "env", lean, "-j1", "-R", work, *out, path],
                            cwd=MATHLIB, env=env, expected=(1,) if refusal else (0,))
        if refusal and not all(part in result for part in refusal):
            raise RuntimeError(f"Unexpected refusal in {name}\n{result}")
        return result

    source = (HERE / "criterion.omg").read_text()
    remainder = (ROOT / "mathematics/arithmetic/divisibility/remainder.omg").read_text()
    divisor = translated(remainder, work)
    # Require the complete generic statement before specializing to Nat.
    reference = (ROOT / "lean/CommonDivisor.lean").read_text()
    divisor += reference.removeprefix("import Init.Prelude\n")
    divisor += """
example (N : Type u) : OmegaProofs.RemainderLaw N :=
  Transported.common_divides_remainder N
"""
    try:
        check_omega(change(remainder, "multiply(m, a, right)", "multiply(m, a, left)"), work)
    except ValueError as exc:
        if "declaration `common_divides_remainder`" not in str(exc) or "TypeMismatch" not in str(exc):
            raise
    else:
        raise RuntimeError("Omega accepted divisibility of the wrong factor")
    transport = translated(source, work)
    omega_controls(source, work)
    imports = compile_lean("Background", background(work), build=True)
    if not {"'Transported.interpolate' does not depend on any axioms",
            "'Transported.floor_loss' does not depend on any axioms"}.issubset(imports.splitlines()):
        raise RuntimeError(imports)
    # The natural-number argument is an independent Lean reference for a
    # source-checked Omega identity. It is not a transported proof.
    odd_square = (ROOT / "lean/OddSquare.lean").read_text()
    challenge = odd_square.removeprefix("import Init.Data.Nat.Lemmas\n") + (HERE / "Primitive.lean").read_text()
    module = "import Background\n" + divisor + transport + challenge
    report = compile_lean("Positive", module, build=True)
    compile_lean("Controls", "import Positive\n" + (HERE / "Controls.lean").read_text())
    expected = ["'Transported.common_divides_remainder' does not depend on any axioms",
                "'Transported.change_exponent' does not depend on any axioms",
                "'Transported.exclude_zero' does not depend on any axioms",
                "'Criterion.primitive' depends on axioms: [propext, Classical.choice, Quot.sound]",
                "'Criterion.fromInteger' depends on axioms: [propext, Classical.choice, Quot.sound]",
                "'Criterion.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound]"]
    if not set(expected).issubset(report.splitlines()):
        raise RuntimeError(report)
    print(*expected, sep="\n")
    check_dependencies(work, lean)

    # Merely carrying a zero to the induced character proves a different conclusion.
    head, _ = source.split("): F = criterion(")
    weaker = translated(head + "): InducedZero = lift(off_pole(below), zero);", work)
    compile_lean("Weaker", "import Init.Prelude\n" + weaker)
    compile_lean("WrongGoal", "import Background\n" + divisor + weaker + challenge,
                 refusal=("Type mismatch", "Transported.exclude_zero", "False"))
    print("Lean refused the weaker goal and checked the exponent, class and pole counterexamples.")


if __name__ == "__main__":
    with TemporaryDirectory(dir=ROOT / ".out") as directory:
        main(Path(directory))
