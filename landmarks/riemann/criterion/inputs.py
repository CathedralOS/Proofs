"""Read the pinned Git ranges and verify Omega's shared Lean inputs."""
from functools import cache
import hashlib
import os
from pathlib import Path
import subprocess
import sys
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MATHLIB = ROOT / ".out/upstream/mathlib4"
SOURCES = HERE.parent / "estimate/sources"
sys.path.insert(0, str(HERE.parent))
from baseline import PIN, REPO


@cache
def _source(repo, blob):
    return subprocess.check_output(["git", "show", blob], cwd=repo).decode().splitlines()


def lines(path, first, last, *, mathlib=False):
    repo = MATHLIB if mathlib else REPO
    revision = (ROOT / "mathlib-revision").read_text().strip() if mathlib else PIN
    prefix = "Mathlib/NumberTheory/" if mathlib else "grh/src/"
    rows = _source(repo, f"{revision}:{prefix}{path}.lean")
    return "\n".join(rows[first - 1:last])


def request(sources=SOURCES):
    ranges = (sources / "ranges").read_text().splitlines()
    return "".join(lines(path.removeprefix("Mathlib/"), int(first), int(last),
                         mathlib=path.startswith("Mathlib/")) + "\n"
                   for path, first, last in map(str.split, ranges)).encode()


class Fragments(NamedTuple):
    premises: str
    scales: str
    criterion: str
    construction: str


def run_projection(sources, data):
    omega = ROOT / ".omega"
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=omega, text=True)
    if revision.strip() != (ROOT / "omega-revision").read_text().strip():
        raise ValueError("Expected the pinned Omega checkout")
    if hashlib.sha256(data).hexdigest() != (sources / "input.sha256").read_text().strip():
        raise ValueError(f"Changed projection inputs in {sources}")
    output = subprocess.check_output(
        [omega / "target/debug/omega", "run", "build.omg"], cwd=sources, input=data,
        env=dict(os.environ, OMEGA_LIBRARY_ROOT=str(omega / "source/library")))
    if hashlib.sha256(output).hexdigest() != (sources / "output.sha256").read_text().strip():
        raise ValueError(f"Changed projection output in {sources}")
    return output.decode()


@cache
def fragments():
    output = run_projection(SOURCES, request())
    return Fragments(*output.removesuffix("\n").split("\0"))


def inputs():
    return fragments().criterion


if __name__ == "__main__":
    print(inputs())
