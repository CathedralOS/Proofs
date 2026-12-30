"""Check the reduction from admissible scale data to all five pinned endpoints."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from inputs import HERE, MATHLIB, ROOT, inputs

sys.path[:0] = [str(ROOT / "tools/correspondence"), str(ROOT / "tools/dependencies"), str(ROOT)]
from baseline import sources
from reflection.factors.check import replace_factors
from estimate.premises import premises
from estimate.scales import scales
from dependent import parse_lean, parse_omega, render
from landmarks import challenge_source
from criterion.audit import Depth, check_dependencies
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


def background(work, pnt=False):
    # Include the existing chain ending at the exact pinned endpoints.
    riemann = HERE.parent
    reflection = riemann / "reflection"
    strip = translated((riemann / "from_strip.omg").read_text(), work)
    primitive = translated((reflection / "primitive.omg").read_text(), work)
    header, body = (reflection / "Primitive.lean").read_text().split("\n", 1)
    factors = translated((reflection / "factors/product.omg").read_text(), work)
    body = replace_factors(body)
    reference = challenge_source("strip", strip)
    if not reference.startswith(header + "\n"):
        raise ValueError("The zeta and reflection proofs require different imports")
    statements = sources("grh")["Statements"].decode().removeprefix("import Mathlib\n")
    estimate = riemann / "estimate"
    integer = translated((estimate / "integer.omg").read_text(), work)
    if pnt:
        from tauberian.pnt import background as pnt_background
        definitions = [pnt_background(work)]
        rounding = []
    else:
        definitions = [inputs(), premises(), scales()]
        rounding = [translated((estimate / "floor.omg").read_text(), work),
                    (estimate / "Floor.lean").read_text()]
    interpolation = translated((estimate / "estimate.omg").read_text(), work)
    return "\n".join([*definitions, integer, (estimate / "Integer.lean").read_text(), *rounding,
                       interpolation, (estimate / "Estimate.lean").read_text(),
                       reference.removeprefix(header), primitive, factors, body, statements,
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


def analytic_source(work):
    from zeros.replay import assembled, imports
    proof = translated((HERE / "zeros/residue.omg").read_text(), work)
    return "\n".join(["import Positive", imports(), assembled(proof),
                      (HERE / "Analytic.lean").read_text()])


def systems_source(work):
    from construction import replay
    from inequality import check as inequality
    proof = translated((HERE.parent / "construction/windows.omg").read_text(), work)
    return "\n".join(["import Analytic", replay.imports(), inequality.imports(),
                      replay.assembled(proof), inequality.body(work), (HERE / "Systems.lean").read_text()])


def main(work, replay=None, depth=Depth.SCALES, restore=None):
    pnt = depth >= Depth.PRIMES
    lean = pinned_tools()
    verify.lean_toolchain()
    if verify.run(["git", "rev-parse", "HEAD"], cwd=MATHLIB).strip() != (ROOT / "mathlib-revision").read_text().strip():
        raise ValueError("Expected the pinned Mathlib checkout")
    env = dict(os.environ, LEAN_PATH=str(work))

    def compile_lean(name, text, *, build=False, refusal=()):
        if build and restore is not None:
            text = restore(name, text)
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
    original = background(work, pnt)
    compiled = original
    if replay:
        from certificate import substitute
        receiver = verify.build_executable("definitions", "--locked", "--manifest-path",
                                           ROOT / "receiver/Cargo.toml", "--example", "definitions")
        for name in ("reflect_zero", "impossible"):
            compiled = substitute(lean, receiver, name, replay / name / f"{name}.certificate", compiled)
    imports = compile_lean("Background", compiled, build=True)
    if not {"'Transported.weighted_sum' does not depend on any axioms",
            "'Transported.interpolate' does not depend on any axioms",
            "'Transported.floor_loss' does not depend on any axioms"}.issubset(imports.splitlines()):
        raise RuntimeError(imports)
    # The natural-number argument is an independent Lean reference for a
    # source-checked Omega identity. It is not a transported proof.
    odd_square = (ROOT / "lean/OddSquare.lean").read_text()
    challenge = odd_square.removeprefix("import Init.Data.Nat.Lemmas\n") + (HERE / "Primitive.lean").read_text()
    if pnt:
        challenge += "\n" + (HERE / "Primes.lean").read_text()
    module = "import Background\n" + divisor + transport + challenge
    report = compile_lean("Positive", module, build=True)
    compile_lean("Controls", "import Positive\n" + (HERE / "Controls.lean").read_text())
    expected = ["'Transported.common_divides_remainder' does not depend on any axioms",
                "'Transported.change_exponent' does not depend on any axioms",
                "'Transported.exclude_zero' does not depend on any axioms",
                "'Criterion.primitive' depends on axioms: [propext, Classical.choice, Quot.sound]",
                "'Criterion.fromScales' depends on axioms: [propext, Classical.choice, Quot.sound]",
                "'Criterion.fromInteger' depends on axioms: [propext, Classical.choice, Quot.sound]",
                "'Criterion.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound]"]
    if pnt:
        expected.append("'Criterion.fromData' depends on axioms: [propext, Classical.choice, Quot.sound]")
    if not set(expected).issubset(report.splitlines()):
        raise RuntimeError(report)
    print(*expected, sep="\n")
    for stage, module, source in [(Depth.ANALYTIC, "Analytic", analytic_source),
                                  (Depth.SYSTEMS, "Systems", systems_source)]:
        if depth >= stage:
            output = compile_lean(module, source(work), build=True)
            check = f"'{stage.theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if check not in output.splitlines():
                raise RuntimeError(output)
            print(check)
    dependencies = check_dependencies(work, lean, depth)
    if replay:
        # Record both input hashes. Only the generated module containing
        # the independently replayed definitions is expected to differ.
        dependencies["replayed_background_sha256"] = dependencies["source_sha256"]["Background"]
        dependencies["source_sha256"]["Background"] = hashlib.sha256(original.encode()).hexdigest()

    # Merely carrying a zero to the induced character proves a different conclusion.
    head, _ = source.split("): F = criterion(")
    weaker = translated(head + "): InducedZero = lift(off_pole(below), zero);", work)
    compile_lean("Weaker", "import Init.Prelude\n" + weaker)
    compile_lean("WrongGoal", "import Background\n" + divisor + weaker + challenge,
                 refusal=("Type mismatch", "Transported.exclude_zero", "False"))
    print("Lean refused the weaker goal and checked the exponent, class and pole counterexamples.")

    return dependencies


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    depth = parser.add_mutually_exclusive_group()
    parser.set_defaults(depth=Depth.SCALES)
    depth.add_argument("--systems", dest="depth", action="store_const", const=Depth.SYSTEMS,
                       help="construct the scales and reduce the main inequality to bounds on forms")
    depth.add_argument("--analytic", dest="depth", action="store_const", const=Depth.ANALYTIC,
                       help="prove both analytic inputs")
    depth.add_argument("--pnt", dest="depth", action="store_const", const=Depth.PRIMES,
                       help="include the weighted prime number theorem proof")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--replay", type=Path, help="use the evidence directory from receiver/definitions.py")
    mode.add_argument("--record", action="store_true", help="replace the checked dependency report")
    args = parser.parse_args()
    with TemporaryDirectory(dir=ROOT / ".out") as directory:
        report = main(Path(directory), args.replay, args.depth)
    if args.replay:
        digest = report.pop("replayed_background_sha256")
        if digest == report["source_sha256"]["Background"]:
            raise SystemExit("Replayed definitions did not change the generated module")
        print(f"Replayed Background SHA-256 {digest}")
    path = HERE / args.depth.report
    if args.record:
        path.write_text(json.dumps(report, indent=2) + "\n")
    elif report != json.loads(path.read_text()):
        raise SystemExit("Dependencies differ from the recorded proof. Review the changes before recording.")
