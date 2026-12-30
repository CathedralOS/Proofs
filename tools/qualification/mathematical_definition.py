"""Require an Omega compiler to distinguish P from an unrelated Q."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]


CASES = {
    "constant": "public let give(P: |proof|::Strict<0>, Q: |proof|::Strict<0>, p: P): RESULT = p;",
    "generic": ("public let give<v: |proof|::Level>("
                "P: |proof|::Strict<v>, Q: |proof|::Strict<v>, p: P): RESULT = p;"),
    "helper": ("let retain(T: |proof|::Strict<0>, x: T): T = x;\n"
               "public let give(P: |proof|::Strict<0>, Q: |proof|::Strict<0>, p: P): "
               "RESULT = retain(P, p);"),
}


def probe(checkout, profile, cases, binary=None):
    root = checkout.resolve()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    compiler = binary.resolve() if binary else root / "target" / profile / "omega"
    library = root / "source/library"
    foundation = "proof/foundation" if (library / "core/proof/foundation.omg").is_file() else "foundation"
    print(f"{root} at {revision} ({compiler})")
    valid = True
    for name in cases:
        print(f"  {name}")
        valid &= check_pair(compiler, library, foundation, CASES[name])
    return valid


def check_pair(compiler, library, foundation, template):
    valid = True
    for result in ("P", "Q"):
        with tempfile.TemporaryDirectory() as temp:
            source = ("use {omega}/language/core/" + foundation + ".omg as proof;\n"
                      + template.replace("RESULT", result) + "\n")
            (Path(temp) / "give.omg").write_text(source)
            run = subprocess.run(
                [compiler, "--check", "give.omg"], cwd=temp, timeout=60, stdin=subprocess.DEVNULL,
                env=dict(os.environ, OMEGA_LIBRARY_ROOT=str(library)),
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )
            if result == "P":
                passed = run.returncode == 0 and "compiled " in run.stdout
            else:
                passed = (run.returncode == 1 and "declaration `give`" in run.stdout
                          and "TypeMismatch" in run.stdout)
            print(f"  {'PASS' if passed else 'FAIL'}  p : {result}  exit {run.returncode}")
            if not passed:
                print(run.stdout.strip())
            valid &= passed
    return valid


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, help="probe only this Omega checkout")
    parser.add_argument("--profile", choices=("debug", "release"), default="release")
    parser.add_argument("--case", action="append", choices=CASES, help="Select a pair of controls. Default is all.")
    parser.add_argument("--binary", type=Path, help="Override the selected checkout's executable")
    args = parser.parse_args()
    if args.binary and not args.checkout:
        parser.error("--binary requires --checkout")
    targets = [(args.checkout, args.profile)] if args.checkout else [
        (ROOT / ".omega", "debug"), (ROOT.parent / "Omega", "release"),
    ]
    success = True
    for checkout, profile in targets:
        try:
            success &= probe(checkout, profile, args.case or CASES, args.binary)
        except (OSError, subprocess.SubprocessError) as error:
            print(f"FAIL {checkout} ({compiler}): {error}", file=sys.stderr)
            success = False
    return 0 if success else 1


if __name__ == "__main__":
    sys.exit(main())
