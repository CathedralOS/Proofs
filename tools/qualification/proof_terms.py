"""Require a compiler to check the actual proof terms and refuse damaged variants."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from mathematical_definition import ROOT

# The declaration must fail in the mathematical kernel. Import errors,
# unimplemented language features, and unrelated diagnostics are failures.
TERMS = (
    ("mathematics/logic/diagonal/cantor.omg", "refute", "forward(p, p)", "p"),
    ("landmarks/riemann/from_strip.omg", "from_strip", "specialize(s, zero));", "zero);"),
    ("landmarks/riemann/reflection/primitive.omg", "reflect_zero", "direct(descend(zero))", "direct(zero)"),
    ("landmarks/riemann/criterion/criterion.omg", "change_exponent",
     "transport(bound(d), estimate(d, congruent))", "estimate(d, congruent)"),
    ("landmarks/poincare/avoid.omg", "avoid", "same(piece(index), inside)", "inside"),
    ("landmarks/poincare/retract_unique.omg", "retract_unique", "lift(x, test, initial)", "initial"),
    ("landmarks/poincare/composition.omg", "compose_left",
     "inner(f(x), pullback::<B, A, Y>(p, test), initial)", "initial"),
)


def check(compiler, library, path, name, step, substitution):
    original = (ROOT / path).read_text()
    if (library / "core/proof/foundation.omg").exists():
        original = original.replace("/core/foundation.omg", "/core/proof/foundation.omg")
    if original.count(step) != 1:
        raise ValueError(f"Expected a unique mutation site in {path}")
    good = True
    for variant in (original, original.replace(step, substitution)):
        with tempfile.TemporaryDirectory() as directory:
            Path(directory, "proof.omg").write_text(variant)
            process = subprocess.run(
                [compiler, "--check", "proof.omg"], cwd=directory, stdin=subprocess.DEVNULL,
                timeout=120, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                env=dict(os.environ, OMEGA_LIBRARY_ROOT=str(library)))
        if variant == original:
            passed = process.returncode == 0 and "compiled " in process.stdout
            kind = "original"
        else:
            passed = (process.returncode == 1 and f"declaration `{name}`" in process.stdout
                      and "TypeMismatch" in process.stdout)
            kind = "mutation"
        print("PASS" if passed else "FAIL", path, kind, flush=True)
        if not passed:
            print(process.stdout.strip(), flush=True)
        good &= passed
    return good


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("--binary", type=Path, help="Override the checkout's default release executable")
    args = parser.parse_args()
    checkout = args.checkout.resolve()
    compiler = (args.binary or checkout / "target/release/omega").resolve()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True)
    print(revision.strip(), compiler)
    results = [check(compiler, checkout / "source/library", *term) for term in TERMS]
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main())
