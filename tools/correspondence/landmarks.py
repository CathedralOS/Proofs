"""Translate Omega to Lean or read back canonical Lean terms, then check the landmark."""

import argparse
import subprocess
import sys
import tempfile
from pathlib import Path

from dependent import declarations, parse_lean, parse_omega, render
from translate import ROOT, check_omega, pinned_tools, run

MATHLIB = ROOT / ".out/upstream/mathlib4"
EXAMPLES = {
    "cantor": ROOT / "mathematics/logic/diagonal/cantor.omg",
    "strip": ROOT / "landmarks/riemann/from_strip.omg",
    "poincare": ROOT / "landmarks/poincare/composition.omg",
}


def cantor_challenge():
    # Reuse only the independently authored statement and its reduction.
    reference = (ROOT / "lean/Cantor.lean").read_text()
    setup, rest = reference.split("theorem missing ", 1)
    _, rest = rest.split("theorem fromMissing ", 1)
    reduction, _ = rest.split("theorem cantor ", 1)
    return setup + "theorem fromMissing " + reduction + """
theorem transportedMissing (rows : A → Set A) : Missing rows :=
  Transported.missing A (fun i j => j ∈ rows i)

theorem transportedCantor (rows : A → Set A) : ¬ Function.Surjective rows :=
  fromMissing rows (transportedMissing rows)

#print axioms transportedCantor
end OmegaProofs.Cantor
"""


def strip_challenge():
    # Preserve the full reference signature and the specialization to zeta.
    # Discard both original proof bodies for the abstract reduction.
    reference = (ROOT / "landmarks/riemann/FromStrip.lean").read_text()
    setup, rest = reference.split("theorem excludeBoundary ", 1)
    _, rest = rest.split("theorem fromStrip ", 1)
    signature, rest = rest.split(":=\n", 1)
    _, reduction = rest.split("end OmegaProofs.Riemann", 1)
    return setup + "theorem fromStrip " + signature + """:=
  Transported.from_strip Point Character F modOne zetaZero trivial nonpositive
    atLeastOne lZero onLine left right specialize strip s zero nontrivial

end OmegaProofs.Riemann""" + reduction


def poincare_challenge():
    reference = (ROOT / "landmarks/poincare/Composition.lean").read_text()
    for theorem, args in (
        ("compose_left", "f p g q holds outer inner x test initial"),
        ("compose_right", "f p g q holds inner outer z test initial"),
        ("continuous_comp", "f g oa ob oc cf cg t opened"),
    ):
        marker = f"theorem {theorem} "
        before, rest = reference.split(marker, 1)
        signature, rest = rest.split(":=\n", 1)
        _, after = rest.split("\n\n", 1)
        replacement = f":=\n  Transported.{theorem} A B C Y {args}\n\n"
        reference = before + marker + signature + replacement + after
    return reference


def challenge_source(name, lean):
    challenge = {"cantor": cantor_challenge, "strip": strip_challenge,
                 "poincare": poincare_challenge}[name]()
    first, rest = challenge.split("\n", 1)
    return first + "\n" + lean + "\n" + rest


def pinned_mathlib():
    revision = (ROOT / "mathlib-revision").read_text().strip()
    if run(["git", "rev-parse", "HEAD"], MATHLIB) != revision:
        raise ValueError("expected the pinned Mathlib checkout")
    return revision


def qualified_sources(name, supplied=None):
    original = EXAMPLES[name].read_text()
    if supplied is None:
        program = parse_omega(original)
        return qualify_program(name, program, render(program, True), original)
    signatures = [sig for sig, _ in declarations(original)]
    return qualify_program(name, parse_lean(supplied, signatures), supplied)


def qualify_program(name, program, lean, original=None):
    """Check a transported program in both languages and apply the independent caller."""
    if parse_lean(lean, [d.signature for d in program]) != program:
        raise ValueError("Lean rendering changed the proof")
    omega = render(program, False)
    if parse_omega(omega) != program:
        raise ValueError("Omega rendering changed the proof")
    lean_bin = pinned_tools()
    pinned_mathlib()

    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)
        if original is not None:
            check_omega(original, path)
        check_omega(omega, path)
        reports = [f"#print axioms Transported.{d.signature.name}" for d in program]
        module = path / "Translated.lean"
        module.write_text(lean + "\n" + "\n".join(reports) + "\n")
        checked = run([lean_bin, module], path)
        for decl in program:
            if f"'Transported.{decl.signature.name}' does not depend on any axioms" not in checked.splitlines():
                raise ValueError(f"unexpected proof dependencies\n{checked}")

        module.write_text(challenge_source(name, lean))
        report = run([lean_bin.with_name("lake"), "env", lean_bin, module], MATHLIB, timeout=180)
        expected = {
            "poincare": ["'Poincare.assemble' depends on axioms: [Quot.sound]",
                         "'Poincare.finish' depends on axioms: [propext, Classical.choice, Quot.sound]"],
            "cantor": ["'OmegaProofs.Cantor.transportedCantor' does not depend on any axioms"],
            "strip": ["'OmegaProofs.Riemann.fromStrip' does not depend on any axioms",
                      "'rhOfDirichletStrip' depends on axioms: [propext, Classical.choice, Quot.sound]"],
        }
        for line in expected[name]:
            if line not in report.splitlines():
                raise ValueError(f"unexpected challenge dependencies\n{report}")
        print(report, file=sys.stderr)
    return lean, omega


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("example", choices=EXAMPLES)
    parser.add_argument("--lean", type=Path, help="read canonical Lean from --emit lean (use from_lean.py for tactics)")
    parser.add_argument("--emit", choices=("lean", "omega"),
                        help="print the selected proof after checking both languages")
    args = parser.parse_args()
    lean, omega = qualified_sources(args.example, args.lean.read_text() if args.lean else None)
    if args.emit:
        sys.stdout.write(lean if args.emit == "lean" else omega)
    print(f"{args.example} passed source checks and the Lean challenge.", file=sys.stderr)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.TimeoutExpired, RecursionError) as exc:
        sys.exit(str(exc))
