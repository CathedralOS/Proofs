"""Recover and replay saved mathematical definitions, then try exchanging their artifacts."""

import argparse
from dataclasses import dataclass
from itertools import permutations
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from verify import COMPILER, build_executable, run


@dataclass(frozen=True)
class Example:
    path: str
    weaker: str
    invalid_body: str
    helper: str | None = None
    independent: bool = False

    def prefix(self, name):
        source = (ROOT / self.path).read_text()
        key = f"let {name}<"
        before, rest = source.split(key)
        body, end, _ = rest.partition(";")
        if not end:
            raise ValueError(f"unterminated declaration: {name}")
        return before + key + body + end + "\n"

    def slice(self, name):
        prefix = self.prefix(name)
        if not self.independent:
            return prefix
        # The two projector proofs are siblings. Only the selected one is
        # reachable from its certificate, even when it comes second.
        header = prefix.split(";", 1)[0] + ";\n\n"
        return header + prefix[prefix.index(f"public let {name}<"):]

    def variants(self, name):
        source = (ROOT / self.path).read_text()
        before, definition = self.prefix(name).split(f"let {name}<")
        before = before.removesuffix("public ")
        header, _ = definition.rsplit("): ", 1)
        prefix = before + f"public let {name}<" + header + "): "
        weaker = prefix + self.weaker + ";\n"
        if self.independent:
            # Keep the other perfectly valid theorem in both refusal cases.
            after = source.split(f"let {name}<")[1].split(";", 1)[1]
            before += after
            weaker += after
        # Damage either the selected declaration or an earlier helper.
        key = f"let {self.helper or name}<"
        start, rest = source.split(key)
        signature, rest = rest.split(" =", 1)
        _, end = rest.split(";", 1)
        invalid = start + key + signature + " = " + self.invalid_body + ";" + end
        return source, before, weaker, invalid


PRODUCT = "landmarks/riemann/inequality/isometry/product.omg"

EXAMPLES = {
    "missing": Example("mathematics/logic/diagonal/cantor.omg",
                       "rows(a, a) -> rows(a, a) -> F = forward(a)", "p", "refute"),
    "reflect_zero": Example("landmarks/riemann/reflection/primitive.omg",
                            "Upper = direct(descend(zero))", "zero"),
    "impossible": Example("landmarks/riemann/reflection/factors/product.omg",
                          "small(a) = bounded", "bounded"),
    "product_idempotent": Example(PRODUCT, "same(mul(p, p), p) = square_p",
                                  "square_q", independent=True),
    "product_symmetric": Example(PRODUCT, "same(adj(p), p) = fixed_p",
                                 "fixed_q", independent=True),
    "avoid": Example("landmarks/poincare/avoid.omg", "piece(index, path(t)) = inside", "inside"),
}

# The recursive field makes the record mathematical. Its carrier in the
# saved artifact retains the definitions preceding it in the signature.
CARRIER = """
data Stamp { case Start; case Next(value: Stamp); }
data ProofEnvelope { marker: Stamp; }
machine envelope(x: ProofEnvelope) ensures |proof|::Identity::<ProofEnvelope>(x, x) { }
"""


def receive(receiver, name, *args, expected=(0,)):
    return run(["mbx", "exec", receiver, name, *args], cwd=COMPILER, expected=expected)


def refuse_psi(receiver, name, path):
    output = path.with_suffix(f".as-{name}.certificate")
    refusal = receive(receiver, name, "extract", path, output, expected=(1,))
    if "no declaration with the exact target" not in refusal or output.exists():
        raise RuntimeError(f"Unexpected extraction result for {path}: {refusal}")


def check_example(receiver, omega, work, name):
    example = EXAMPLES[name]
    source, omitted, weaker, invalid = example.variants(name)
    env = dict(os.environ, OMEGA_LIBRARY_ROOT=str(COMPILER / "source/library"))

    def emit(label, text, expected=(0,)):
        # Omega can read siblings. Give each specimen its own source root.
        directory = work / label
        directory.mkdir()
        (directory / "main.omg").write_text(text)
        return run(["mbx", "exec", omega, "--emit-psi", work / f"{label}.psi", "main.omg"],
                   cwd=directory, env=env, expected=expected)

    print(f"Checking {name}", flush=True)
    emit(name, source + CARRIER)
    psi = work / f"{name}.psi"
    cert = work / f"{name}.certificate"
    print(receive(receiver, name, "extract", psi, cert), end="")
    print(receive(receiver, name, "verify", cert), end="")
    print(receive(receiver, name, "controls", cert), end="", flush=True)

    for label, text in [("bare", source), ("omitted", omitted + CARRIER),
                        ("weaker", weaker + CARRIER)]:
        emit(label, text)
        refuse_psi(receiver, name, work / f"{label}.psi")
        print(f"Refused {label}.psi because it has no matching declaration.")

    absent = receive(receiver, "module", work / "bare.psi", expected=(1,))
    if "no definition-bearing carrier" not in absent:
        raise RuntimeError(f"Unexpected empty module verdict: {absent}")
    refusal = emit("invalid", invalid + CARRIER, expected=(1,))
    damaged = example.helper or name
    if (f"declaration `{damaged}`" not in refusal or "TypeMismatch" not in refusal
            or (work / "invalid.psi").exists()):
        raise RuntimeError(f"Unexpected invalid proof result: {refusal}")
    print(f"Omega refused the invalid {damaged} body before publication.", flush=True)
    return psi, cert


def replay(selected=None):
    revision = (ROOT / "omega-revision").read_text().strip()
    if run(["git", "rev-parse", "HEAD"], cwd=COMPILER).strip() != revision:
        raise RuntimeError("Expected the pinned Omega checkout.")
    omega = COMPILER / "target/debug/omega"
    if not omega.is_file():
        raise RuntimeError("Prepare the pinned compiler with verify.py first.")
    receiver = build_executable("definitions", "--locked", "--manifest-path", HERE / "Cargo.toml",
                                "--example", "definitions")
    prefix = "cantor" if selected == "missing" else selected or "definitions"
    work = Path(tempfile.mkdtemp(prefix=f"{prefix}-", dir=HERE / "target"))
    print(f"Omega {revision}, evidence in {work}", flush=True)
    artifacts = {}
    for name in ([selected] if selected else EXAMPLES):
        directory = work if selected else work / name
        directory.mkdir(exist_ok=True)
        artifacts[name] = check_example(receiver, omega, directory, name)

    for requested, supplied in permutations(artifacts, 2):
        psi, cert = artifacts[supplied]
        if EXAMPLES[requested].path == EXAMPLES[supplied].path:
            # Both Psi files carry both proofs. Requesting either one
            # must recover exactly the corresponding standalone certificate.
            other = psi.with_suffix(f".as-{requested}.certificate")
            receive(receiver, requested, "extract", psi, other)
            if other.read_bytes() != artifacts[requested][1].read_bytes():
                raise RuntimeError(f"Inconsistent sibling proof of {requested}")
            print(f"Recovered {requested} from the shared {supplied} module.")
        else:
            refuse_psi(receiver, requested, psi)
        refusal = receive(receiver, requested, "verify", cert, expected=(1,))
        if "different judgment" not in refusal:
            raise RuntimeError(f"Unexpected certificate refusal: {refusal}")
        print(f"Refused the {supplied} certificate for {requested}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", nargs="?", choices=EXAMPLES, help="default: all, with substitutions")
    replay(parser.parse_args().target)
