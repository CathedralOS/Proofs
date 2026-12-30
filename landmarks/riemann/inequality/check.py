"""Qualify the finite-dimensional argument against the exact projected star goal."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "criterion"))
from inputs import ROOT, MATHLIB, inputs
from baseline import PIN, REPO
from estimate.premises import premises
from estimate.scales import scales
from reflection.factors.check import translated
from translate import check_omega, pinned_tools
import verify


def excerpts(folder, *paths, work_budget=None):
    """Send the pinned Git blobs to an Omega program and verify its complete output."""
    pinned_tools()
    data = subprocess.check_output(["git", "show", *(f"{PIN}:grh/src/{path}.lean" for path in paths)], cwd=REPO)
    budget = [] if work_budget is None else ["--psi-work-budget", str(work_budget)]
    output = subprocess.check_output(
        [verify.COMPILER / "target/debug/omega", "run", *budget, "build.omg"], input=data,
        cwd=folder, env=dict(os.environ, OMEGA_LIBRARY_ROOT=str(verify.COMPILER / "source/library")))
    if hashlib.sha256(output).hexdigest() != (folder / "output.sha256").read_text().strip():
        raise ValueError(f"Changed pinned source excerpts in {folder}")
    return output.decode().removesuffix("\n")


def imports():
    return "\n".join(line for name in ("Gram", "Index")
                     for line in (HERE / f"{name}.lean").read_text().splitlines()
                     if line.startswith("import Mathlib.")) + "\n"


def geometry():
    return "\n".join((HERE / f"{name}.lean").read_text().split("\n\n", 1)[1]
                     for name in ("Gram", "Index", "Forms"))


def body(work):
    proof = translated((HERE / "cancel.omg").read_text(), work)
    return "\n".join([geometry(), proof, (HERE / "Comparison.lean").read_text()])


def main(work):
    lean = pinned_tools()
    verify.lean_toolchain()
    revision = verify.run(["git", "rev-parse", "HEAD"], cwd=MATHLIB).strip()
    if revision != (ROOT / "mathlib-revision").read_text().strip():
        raise ValueError("Expected the pinned Mathlib checkout")

    def check(name, source, *, build=False, refusal=()):
        path = work / f"{name}.lean"
        path.write_text(source)
        out = ["-o", path.with_suffix(".olean")] if build else []
        report = verify.run([lean.with_name("lake"), "env", lean, "-j1", "-R", work, *out, path],
                            cwd=MATHLIB, env=dict(os.environ, LEAN_PATH=str(work)),
                            expected=(1,) if refusal else (0,))
        if refusal and not all(part in report for part in refusal):
            raise RuntimeError(f"Unexpected refusal: {report}")
        return report

    source = (HERE / "cancel.omg").read_text()
    proof = translated(source, work)
    for before, after in (
        ("budget, dim)", "budget, sign)"),
        ("small, sign)", "small, cap)"),
        ("many, cap)", "small, cap)"),
        ("divide(r, limit, n, count,", "divide(r, limit, n, dim,"),
    ):
        if source.count(before) != 1:
            raise RuntimeError(f"Expected exactly one {before}")
        try:
            check_omega(source.replace(before, after), work)
        except ValueError as exc:
            if "declaration `cancel_average`" in str(exc) and "ArgumentTypeMismatch" in str(exc):
                continue
            raise
        raise RuntimeError(f"Omega accepted replacing {before} with {after}")
    print("Omega rejected four changes of evidence for signs, share and division.")

    check("Background", imports() + inputs() + premises() + scales() + geometry(), build=True)
    challenge = (HERE / "Comparison.lean").read_text()
    report = check("Comparison", "import Background\n" + proof + challenge)
    expected = ["'Transported.cancel_average' does not depend on any axioms",
                "'Inequality.existsLarge' depends on axioms: [propext, Classical.choice, Quot.sound]",
                "'Inequality.star' depends on axioms: [propext, Classical.choice, Quot.sound]"]
    if not set(expected).issubset(report.splitlines()):
        raise RuntimeError(report)
    print(*expected, sep="\n")

    head, _ = source.split("): le(r, limit) =")
    weaker = translated(head + "): le(n, t) = small;", work)
    check("Weaker", "import Init.Prelude\n" + weaker)
    check("WrongGoal", "import Background\n" + weaker + challenge,
          refusal=("Type mismatch", "Transported.cancel_average", "45 *"))
    print("Lean refused the dimension inequality in place of the remainder bound.")


if __name__ == "__main__":
    with TemporaryDirectory(dir=ROOT / ".out") as directory:
        main(Path(directory))
