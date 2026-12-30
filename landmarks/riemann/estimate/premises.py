"""Read the recorded Git ranges and check Omega's two numerical projections."""
import argparse
from functools import cache
import hashlib
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SOURCES = HERE / "sources"
sys.path.insert(0, str(HERE.parent / "criterion"))
from inputs import ROOT, inputs, lines


def request():
    fields = "Data/FieldsAndPlaces"
    bound = "OneSidedBound"
    data = "Data/AdmissibleData"
    pnt = "Zeros/PrimeNumberTheorem"
    ranges = (
        (fields, 63, 80), (bound, 125, 128), (bound, 159, 160),
        (fields, 103, 104), (fields, 110, 110),
        (data, 78, 95), (data, 99, 124), (data, 132, 132), (data, 171, 175),
        (data, 188, 188), (data, 215, 215), ("PrimeSums", 179, 180),
        ("Data/Existence", 898, 906), ("MainInequality", 87, 88),
        (pnt, 36, 36), (pnt, 217, 218),
        (bound, 95, 98), (bound, 74, 76), (bound, 33, 35),
    )
    return "".join(lines("New/Reduction/" + path, first, last) + "\n"
                   for path, first, last in ranges).encode()


@cache
def projection():
    omega = ROOT / ".omega"
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=omega, text=True)
    if revision.strip() != (ROOT / "omega-revision").read_text().strip():
        raise ValueError("Expected the pinned Omega checkout")
    data = request()
    if hashlib.sha256(data).hexdigest() != (SOURCES / "input.sha256").read_text().strip():
        raise ValueError("Changed estimate source ranges")
    output = subprocess.check_output(
        [omega / "target/debug/omega", "run", "build.omg"], cwd=SOURCES, input=data,
        env=dict(os.environ, OMEGA_LIBRARY_ROOT=str(omega / "source/library")))
    if hashlib.sha256(output).hexdigest() != (SOURCES / "output.sha256").read_text().strip():
        raise ValueError("Changed estimate projection")
    bounds, numerical = output.decode().split("\0")
    return bounds, numerical


def premises():
    return projection()[0]


def scales():
    return projection()[1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scales", action="store_true", help="include the numerical scale projection")
    args = parser.parse_args()
    print(inputs(), premises(), sep="\n")
    if args.scales:
        print(scales())
