"""Check the Omega strip reduction and its Lean interpretation."""
import os
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from baseline import HERE, sources

sys.path.insert(0, str(HERE.parents[1]))
import verify


def replace_once(text, original, replacement):
    if text.count(original) != 1:
        raise RuntimeError(f"Expected one occurrence of {original!r}")
    return text.replace(original, replacement)


def check_omega(work):
    omega = verify.prepare_compiler()
    env = dict(os.environ, OMEGA_LIBRARY_ROOT=str(verify.COMPILER / "source" / "library"))
    source = (HERE / "from_strip.omg").read_text(encoding="utf-8")
    (work / "challenge.omg").write_bytes((HERE / "challenge.omg").read_bytes())

    def check(text, target="challenge.omg", refusal=None):
        (work / "from_strip.omg").write_text(text, encoding="utf-8")
        log = verify.run(["mbx", "exec", omega, "--check", target], cwd=work, env=env,
                         expected=(1,) if refusal else (0,))
        if refusal and not all(part in log for part in refusal):
            raise RuntimeError(f"Unexpected Omega refusal: {log}")

    check(source)
    for before, after in (
        ("specialize(s, zero));", "zero);"),
        ("right(s, zero), specialize", "left(s, zero), specialize"),
    ):
        check(replace_once(source, before, after), "from_strip.omg",
              ("mathematical declaration `from_strip`", "mathematical kernel: ArgumentTypeMismatch"))

    # A valid proof of a different statement must fail the independent caller.
    head, marker, _ = source.partition("): on_line(s) = strip(")
    if not marker:
        raise RuntimeError("Missing critical-line conclusion")
    echo = head + "): zeta_zero(s) = zero;\n"
    check(echo, "from_strip.omg")
    check(echo, refusal=("mathematical declaration `challenge`", "mathematical kernel: TypeMismatch"))
    print("Omega checked the abstract reduction and refused three substitutions.")


def check_lean(work):
    # Use the exact upstream definitions under the narrower import of FromStrip.
    definitions = sources("grh")["Statements"].decode()
    if not definitions.startswith("import Mathlib\n"):
        raise RuntimeError("Unexpected upstream statement header")
    proof = (HERE / "FromStrip.lean").read_text(encoding="utf-8")
    challenge = """
example : DirichletLZerosOnLine → RiemannHypothesis := rhOfDirichletStrip
example : DirichletLZerosOnLine → RiemannZetaZerosOnLine := rhOfDirichletStrip
"""
    lean, _ = verify.lean_toolchain()
    checkout, lake, env = verify.prepare_mathlib(lean, {"Mathlib.NumberTheory.LSeries.Nonvanishing"})

    def run(source, name, code):
        path = work / name
        path.write_text(source, encoding="utf-8")
        return verify.run([lake, "env", lean, path], cwd=checkout, env=env, expected=(code,))

    positive = run(proof + "\n" + definitions.removeprefix("import Mathlib\n") + challenge, "Positive.lean", 0)
    for expected in (
        "'OmegaProofs.Riemann.fromStrip' does not depend on any axioms",
        "'rhOfDirichletStrip' depends on axioms: [propext, Classical.choice, Quot.sound]",
    ):
        if expected not in positive.splitlines():
            raise RuntimeError(positive)
        print(expected)

    negative = run(replace_once(proof, "s.re = 1 / 2", "s.re = 1 / 3"), "Negative.lean", 1)
    if not all(s in negative for s in (
        "error: Type mismatch", "has type", "→ z.re = 1 / 3",
        "but is expected to have type", "→ z.re = 1 / 2",
    )):
        raise RuntimeError(f"Unexpected negative control result: {negative}")
    print("Both conditional endpoints checked. Lean refused the 1/3 substitution.")


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        check_omega(Path(directory))
        check_lean(Path(directory))
