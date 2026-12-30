"""Check the Omega strip reduction and its five conditional Lean endpoints."""
import os
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from baseline import HERE, sources

sys.path.insert(0, str(HERE.parents[1]))
import verify

sys.path.insert(0, str(verify.ROOT / "tools" / "correspondence"))
from dependent import parse_omega, render
from landmarks import challenge_source


def replace_once(text, original, replacement):
    if text.count(original) != 1:
        raise RuntimeError(f"Expected one occurrence of {original!r}")
    return text.replace(original, replacement)


def check_omega(work, omega, source):
    env = dict(os.environ, OMEGA_LIBRARY_ROOT=str(verify.COMPILER / "source" / "library"))
    (work / "challenge.omg").write_bytes((HERE / "challenge.omg").read_bytes())

    def check(text, target="challenge.omg", refusal=None):
        (work / "from_strip.omg").write_text(text, encoding="utf-8")
        log = verify.run(["mbx", "exec", omega, "--check", target], cwd=work, env=env,
                         expected=(1,) if refusal else (0,))
        if refusal and not all(part in log for part in refusal):
            raise RuntimeError(f"Unexpected Omega refusal: {log}")

    check(source)
    for name, before, after in (
        ("from_strip", "specialize(s, zero));", "zero);"),
        ("from_strip", "right(s, zero), specialize", "left(s, zero), specialize"),
        ("right_of_half", "boundary(c, s, away, zero)", "boundary(c, s, zero, zero)"),
        ("primitive_strip", "lower, upper, zero);", "upper, lower, zero);"),
    ):
        check(replace_once(source, before, after), "from_strip.omg",
              (f"mathematical declaration `{name}`", "mathematical kernel: ArgumentTypeMismatch"))

    # Valid proofs of different statements must fail the independent callers.
    for name, start, weaker in (
        ("challenge", "): on_line(s) = strip(mod_one,", "): zeta_zero(s) = zero;"),
        ("challenge_right", "): F = off_line(", "): l_zero(c, s) = zero;"),
        ("challenge_primitive", "): on_line(s) = strip(c,", "): primitive(c) = prim;"),
    ):
        head, tail = source.split(start)
        echo = head + weaker + tail.split(";", 1)[1]
        check(echo, "from_strip.omg")
        check(echo, refusal=(f"mathematical declaration `{name}`", "mathematical kernel: TypeMismatch"))
    print("Omega checked the three reductions and refused seven substitutions.")


def check_lean(work, lean, mathlib, source):
    # Supply the transported proofs and use the exact upstream definitions under
    # the narrower import of FromStrip. No upstream theorem enters the scope.
    definitions = sources("grh")["Statements"].decode()
    if not definitions.startswith("import Mathlib\n"):
        raise RuntimeError("Unexpected upstream statement header")
    proof = challenge_source("strip", render(parse_omega(source), True))
    endpoints = (HERE / "Endpoints.lean").read_text(encoding="utf-8")
    challenge = """
example : DirichletLZerosOnLine →
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := OmegaProofs.Riemann.endpoints
"""
    statements = definitions.removeprefix("import Mathlib\n")
    module = "\n".join((proof, statements, endpoints, challenge))
    checkout, lake, env = mathlib

    def run(text, name, code):
        path = work / name
        path.write_text(text, encoding="utf-8")
        return verify.run([lake, "env", lean, path], cwd=checkout, env=env, expected=(code,))

    # Preserve the independent, handwritten zeta proof as a second check.
    reference = (HERE / "FromStrip.lean").read_text(encoding="utf-8")
    original = run(reference + "\n" + statements + """
example : DirichletLZerosOnLine → RiemannHypothesis := rhOfDirichletStrip
example : DirichletLZerosOnLine → RiemannZetaZerosOnLine := rhOfDirichletStrip
""", "Reference.lean", 0)
    positive = run(module, "Positive.lean", 0)
    for expected in (
        "'OmegaProofs.Riemann.fromStrip' does not depend on any axioms",
        "'Transported.right_of_half' does not depend on any axioms",
        "'Transported.primitive_strip' does not depend on any axioms",
        "'rhOfDirichletStrip' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OmegaProofs.Riemann.rightOfHalf' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OmegaProofs.Riemann.primitiveStrip' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'OmegaProofs.Riemann.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound]",
    ):
        if expected not in positive.splitlines():
            raise RuntimeError(positive)
        if expected.startswith(("'OmegaProofs.Riemann.fromStrip'", "'rhOfDirichletStrip'")):
            if expected not in original.splitlines():
                raise RuntimeError(original)
        print(expected)

    negative = run(replace_once(proof, "s.re = 1 / 2", "s.re = 1 / 3"), "Third.lean", 1)
    if not all(s in negative for s in (
        "error: Type mismatch", "has type", "→ z.re = 1 / 3",
        "but is expected to have type", "→ z.re = 1 / 2",
    )):
        raise RuntimeError(f"Unexpected critical-line refusal: {negative}")
    negative = run(replace_once(module, "fun c z => c ≠ 1 ∨ z ≠ 1", "fun _ _ => True"),
                   "Pole.lean", 1)
    if not all(s in negative for s in (
        "error: Application type mismatch", "exception", "True", "c ≠ 1 ∨",
    )):
        raise RuntimeError(f"Unexpected pole refusal: {negative}")
    print("All five conditional endpoints checked. Lean refused 1/3 and the missing pole exception.")


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        source = (HERE / "from_strip.omg").read_text(encoding="utf-8")
        check_omega(Path(directory), verify.prepare_compiler(), source)
        lean, _ = verify.lean_toolchain()
        mathlib = verify.prepare_mathlib(lean, {"Mathlib.NumberTheory.LSeries.Nonvanishing"})
        check_lean(Path(directory), lean, mathlib, source)
