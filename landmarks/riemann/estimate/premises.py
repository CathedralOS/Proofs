"""Inspect the integer and floor bounds, optionally including numerical scales."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "criterion"))
from inputs import fragments, inputs


def premises():
    return fragments().premises


def scales():
    return fragments().scales


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scales", action="store_true", help="include the numerical scale projection")
    args = parser.parse_args()
    print(inputs(), premises(), sep="\n")
    if args.scales:
        print(scales())
