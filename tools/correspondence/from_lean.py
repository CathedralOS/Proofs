"""Translate a handwritten Lean proof to Omega and check its independent Lean caller."""

import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

from dependent import declarations, render
from landmarks import EXAMPLES, MATHLIB, pinned_mathlib, qualify_program
from lower import lower_extracted
from translate import ROOT, pinned_tools, run

# Source names and interfaces only. Proof terms come from Lean's elaborator.
SOURCES = {
    "cantor": ROOT / "lean/Cantor.lean",
    "strip": ROOT / "landmarks/riemann/FromStrip.lean",
}
THEOREMS = {
    "cantor": {"OmegaProofs.Cantor.missing": "missing"},
    "strip": {"OmegaProofs.Riemann.excludeBoundary": "exclude",
              "OmegaProofs.Riemann.fromStrip": "from_strip"},
}


def probe(name, source, signatures):
    extractor = Path(__file__).with_name("Extract.lean").read_text()
    header, body = extractor.split("\n", 1)
    lines = [header, source, body]
    for theorem, interface in THEOREMS[name].items():
        sig = signatures[interface]
        witness = "@" + theorem
        if name == "cantor":
            # Set wraps a predicate in the pinned Mathlib. Check the reverse of
            # the independent caller's membership interpretation.
            witness = f"fun A rows => {witness} A (fun i => Set.ofPred (rows i))"
        lines.extend([f"example : {sig.lean_type} := {witness}",
                      f"#print axioms {theorem}",
                      f"run_meta ReadProof.extract `{theorem} {len(sig.variables)}"])
    return "\n".join(lines) + "\n"


def extract(name, source):
    signatures = {sig.name: sig for sig, _ in declarations(EXAMPLES[name].read_text())}
    lean = pinned_tools()
    pinned_mathlib()
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "Source.lean"
        path.write_text(probe(name, source, signatures))
        report = run([lean.with_name("lake"), "env", lean, path], MATHLIB, timeout=180)

    for theorem in THEOREMS[name]:
        if f"'{theorem}' does not depend on any axioms" not in report.splitlines():
            raise ValueError(f"expected an axiom-free proof of {theorem}")
    return lower_extracted(report, THEOREMS[name], signatures)


def checked_translation(name, source):
    program = extract(name, source)
    return qualify_program(name, program, render(program, True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("example", choices=SOURCES)
    parser.add_argument("--source", type=Path, help="trusted Lean source defining the same theorems")
    parser.add_argument("--emit", choices=("lean", "omega"), default="omega",
                        help="print the checked Omega proof (default) or its Lean translation")
    args = parser.parse_args()
    source = (args.source or SOURCES[args.example]).read_text()
    lean, omega = checked_translation(args.example, source)
    sys.stdout.write(lean if args.emit == "lean" else omega)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.TimeoutExpired, RecursionError) as exc:
        sys.exit(str(exc))
