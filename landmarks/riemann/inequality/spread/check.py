"""Check the restricted second-moment argument against System.Bounds."""
import argparse
from functools import cache
import hashlib
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))

from inequality.check import MATHLIB, ROOT, imports as geometry_imports, geometry
from baseline import PIN, REPO
from reflection.factors.check import translated
from translate import check_omega, pinned_tools
import verify


@cache
def source_parts():
    """Pass pinned blobs to the Omega extractor once per replay."""
    pinned_tools()
    prefix = f"{PIN}:grh/src/New/Spanning/SecondMoment/"
    data = subprocess.check_output(["git", "show", prefix + "PositiveType.lean",
                                    prefix + "FewTranslates.lean"], cwd=REPO)
    output = subprocess.check_output(
        [verify.COMPILER / "target/debug/omega", "run", "build.omg"], input=data,
        cwd=HERE / "sources", env=dict(os.environ, OMEGA_LIBRARY_ROOT=str(verify.COMPILER / "source/library")))
    if hashlib.sha256(output).hexdigest() != (HERE / "sources/output.sha256").read_text().strip():
        raise ValueError("Changed the pinned second moment argument")
    header, body = output.decode().removesuffix("\n").split("\n\n", 1)
    return header + "\n", body


def imports():
    return source_parts()[0]


def part(name):
    return (HERE / (name + ".lean")).read_text()


def body(work):
    """Append after inequality.check.geometry(), with imports() at the top."""
    proof = translated((HERE / "contract.omg").read_text(), work)
    return "\n".join([source_parts()[1], part("Restriction"), proof, part("Greedy"), part("Witness")])


def comparison():
    """Append after body(work) when cancel_average is already in scope."""
    return part("Sharp")


def controls(source, work):
    for before, after in [
        ("tangent, active)", "tangent, positive)"),
        ("induction, positive)", "induction, active)"),
        ("gap, tangent, active)", "gap, induction, active)"),
    ]:
        if source.count(before) != 1:
            raise ValueError(f"Expected exactly one occurrence of {before}")
        try:
            check_omega(source.replace(before, after), work)
        except ValueError as exc:
            if "declaration `contract`" in str(exc) and "ArgumentTypeMismatch" in str(exc):
                continue
            raise
        raise RuntimeError(f"Omega accepted substitution of {after}")
    print("Omega rejected all three substitutions of sign or comparison evidence.", flush=True)


def main(work, *, sharp=False):
    lean = pinned_tools()
    verify.lean_toolchain()
    if verify.run(["git", "rev-parse", "HEAD"], cwd=MATHLIB).strip() != (
            ROOT / "mathlib-revision").read_text().strip():
        raise ValueError("Expected the pinned Mathlib checkout")

    def check(name, text, *, build=False, refusal=()):
        path = work / f"{name}.lean"
        path.write_text(text)
        out = ["-o", path.with_suffix(".olean")] if build else []
        result = verify.run(
            ["nice", "-n", "14", lean.with_name("lake"), "env", lean, "-j1",
             "-R", work, *out, path], cwd=MATHLIB, env=dict(os.environ, LEAN_PATH=str(work)),
            expected=(1,) if refusal else (0,))
        if not all(message in result for message in refusal):
            raise RuntimeError(result)
        return result

    source = (HERE / "contract.omg").read_text()
    proof = translated(source, work)
    controls(source, work)
    prefix, _ = source.split("): le(next, mul(decay, limit)) =")
    weaker = translated(prefix + "): le(next, mul(factor, gap)) = step;", work)
    check("Weaker", "import Init.Prelude\n" + weaker)
    check("Background", geometry_imports() + imports() + geometry() + source_parts()[1] +
          part("Restriction"), build=True)
    header = "import Background\n"
    names = ["enough", "bounds"]
    checks = ["contract"]
    parts = [header, proof, part("Greedy"), part("Witness")]
    if sharp:
        parts.extend([translated((HERE.parent / "cancel.omg").read_text(), work), comparison()])
        names.extend(["comparison21", "budget20Fails"])
        checks.append("cancel_average")
    parts.extend(f"#print axioms Transported.{name}" for name in checks)
    parts.extend(f"#print axioms Inequality.Spread.{name}" for name in names)
    report = check("Challenge", "\n".join(parts))
    expected = [f"'Transported.{name}' does not depend on any axioms" for name in checks]
    expected.extend(f"'Inequality.Spread.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    for name in names)
    if not set(expected).issubset(report.splitlines()):
        raise RuntimeError(report)
    print(*expected, sep="\n", flush=True)
    check("WrongGoal", header + weaker + part("Greedy"),
          refusal=("Application type mismatch", "Transported.contract", "(1 - rate) * gap b F"))
    print("Lean refused the unmodified step in place of the contraction estimate.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sharp", action="store_true", help="also prove the coefficient-21 bound")
    options = parser.parse_args()
    with TemporaryDirectory(dir=ROOT / ".out") as directory:
        main(Path(directory), sharp=options.sharp)
