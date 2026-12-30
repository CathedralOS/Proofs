"""Verify the clipped-sum proof of both regularity estimates."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from boundary import HERE, MATHLIB, ROOT, inputs, premises, sources
from criterion.check import change, translated
from translate import check_omega, pinned_tools
import verify


def background(work):
    estimate = HERE.parent / "estimate"
    floor = translated((estimate / "floor.omg").read_text(), work)
    _, regularity, _ = sources()
    return "\n".join([inputs(), premises(), floor, (estimate / "Floor.lean").read_text(),
                      regularity])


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

    source = (HERE / "clipped.omg").read_text()
    proof = translated(source, work)
    for before, after in (
        ("difference(a, b, ordered)", "difference(b, a, ordered)"),
        ("above(sub(x, b))", "positive(sub(x, b))"),
        ("split(x, a, b)", "split(x, b, a)"),
    ):
        try:
            check_omega(change(source, before, after), work)
        except ValueError as exc:
            if "declaration `clipped_shift`" in str(exc) and "ArgumentTypeMismatch" in str(exc):
                continue
            raise
        raise RuntimeError(f"Omega accepted replacing {before} with {after}")
    print("Omega refused the reversed order, wrong clipping bound and reversed difference.")

    check("Background", background(work), build=True)
    challenge = (HERE / "Lipschitz.lean").read_text()
    report = check("Lipschitz", "import Background\n" + proof + challenge)
    expected = ["'Transported.clipped_shift' does not depend on any axioms",
                "'Remainder.relative' depends on axioms: [propext, Classical.choice, Quot.sound]",
                "'Remainder.localBound' depends on axioms: [propext, Classical.choice, Quot.sound]"]
    if not set(expected).issubset(report.splitlines()):
        raise RuntimeError(report)
    print(*expected, sep="\n")

    # The raw difference bound alone need not bound its positive part.
    head, _ = source.split("): le(clip(sub(x, a)), add(clip(sub(x, b)), sub(b, a))) =")
    weaker = translated(head + "): le(sub(x, a), add(sub(x, b), sub(b, a))) = split(x, a, b);",
                        work)
    check("Weaker", "import Init.Prelude\n" + weaker)
    check("WrongGoal", "import Background\n" + weaker + challenge,
          refusal=("Type mismatch", "Transported.clipped_shift", "max"))
    print("Lean refused the raw difference in place of its clipped bound.")


if __name__ == "__main__":
    with TemporaryDirectory(dir=ROOT / ".out") as directory:
        main(Path(directory))
