"""Check and translate one constructive implication proof between Lean and Omega."""

import argparse
import os
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OMEGA = ROOT / ".omega"
OTHER = {".lean": ".omg", ".omg": ".lean"}
NAME = r"[a-z][a-z0-9_]*"
ATOM = r"[A-Z]"


def tokens(text):
    return re.findall(r"[a-zA-Z0-9_]+|->|:=|\S", text)


@dataclass(frozen=True)
class Claim:
    name: str
    atoms: tuple
    premises: dict
    goal: str

    @classmethod
    def parse(cls, text):
        """Read an independent statement in the common first-order fragment."""
        binder = rf"\( {NAME} : {ATOM}(?: -> {ATOM})* \)"
        match = re.fullmatch(
            rf"({NAME}) ((?:\( {ATOM} : Prop \) )+)((?:{binder} )+): ({ATOM})",
            " ".join(tokens(text)),
        )
        if match is None:
            raise ValueError("unsupported challenge")
        name, declarations, hypotheses, goal = match.groups()
        atoms = tuple(re.findall(r"\( ([A-Z]) :", declarations))
        premises = {}
        if len(set(atoms)) != len(atoms) or goal not in atoms:
            raise ValueError("repeated or unknown proposition")
        for key, signature in re.findall(r"\( (\w+) : ([^)]+) \)", hypotheses):
            types = signature.split(" -> ")
            if key in premises or key == name or not set(types) <= set(atoms):
                raise ValueError("duplicate binder or unknown proposition")
            premises[key] = types
        return cls(name, atoms, premises, goal)

    def header(self, language):
        bindings = [(p, " -> ".join(t)) for p, t in self.premises.items()]
        if language == ".lean":
            params = [(p, "Prop") for p in self.atoms] + bindings
            args = " ".join(f"({p} : {t})" for p, t in params)
            return f"import Init.Prelude\n\ntheorem {self.name} {args} : {self.goal} :=\n  "
        params = [(p, "|proof|::Strict<0>") for p in self.atoms] + bindings
        args = ",\n    ".join(f"{p}: {t}" for p, t in params)
        return ("use {omega}/language/core/foundation.omg as proof;\n\n"
                f"public let {self.name}(\n    {args}\n): {self.goal} = ")


@dataclass(frozen=True)
class Term:
    head: str
    args: tuple

    def render(self, language):
        if not self.args:
            return self.head
        if language == ".lean":
            parts = [self.head]
            for arg in self.args:
                body = arg.render(language)
                parts.append(f"({body})" if arg.args else body)
            return " ".join(parts)
        return self.head + "(" + ", ".join(arg.render(language) for arg in self.args) + ")"


def read_proof(claim, source, language):
    """Consume all tokens, checking each application against its declared type."""
    stream = iter(tokens(source))

    def expect(token):
        if next(stream, None) != token:
            raise ValueError(f"expected {token!r} in {claim.name}")

    for token in tokens(claim.header(language)):
        expect(token)

    def application(goal, nested=False):
        head = next(stream, None)
        grouped = language == ".lean" and nested and head == "("
        if grouped:
            head = next(stream, None)
        if head not in claim.premises:
            raise ValueError(f"unbound proof variable {head!r}")
        *inputs, result = claim.premises[head]
        if result != goal:
            raise ValueError(f"{head} yields {result}, expected {goal}")
        args = []
        if inputs and language == ".omg":
            expect("(")
        for index, premise in enumerate(inputs):
            if language == ".omg" and index:
                expect(",")
            args.append(application(premise, True))
        if inputs and language == ".omg":
            expect(")")
        if language == ".lean" and nested and bool(inputs) != grouped:
            raise ValueError("use parentheses exactly around nested applications")
        if grouped:
            expect(")")
        return Term(head, tuple(args))

    term = application(claim.goal)
    if language == ".omg":
        expect(";")
    if next(stream, None) is not None:
        raise ValueError("trailing input")
    return term


def translate(claim, source, language):
    target = OTHER[language]
    term = read_proof(claim, source, language)
    result = claim.header(target) + term.render(target) + (";\n" if target == ".omg" else "\n")
    if read_proof(claim, result, target) != term:
        raise ValueError("translation changed the proof tree")
    return result


def run(args, cwd, timeout=60, **env):
    proc = subprocess.run(args, cwd=cwd, env={**os.environ, **env}, timeout=timeout,
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise ValueError(f"{args[0]} exited {proc.returncode}\n{proc.stdout}")
    return proc.stdout.strip()


def pinned_tools():
    lean_bin = os.getenv("LEAN") or "lean"
    expected = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    if not run([lean_bin, "--version"], ROOT).startswith(f"Lean (version {expected},"):
        raise ValueError(f"expected Lean {expected}")
    # Resolve elan in the repository, before switching to an isolated directory.
    lean_bin = Path(run([lean_bin, "--print-prefix"], ROOT)) / "bin/lean"
    if run(["git", "rev-parse", "HEAD"], OMEGA) != (ROOT / "omega-revision").read_text().strip():
        raise ValueError("expected the pinned Omega checkout")
    return lean_bin


def check_omega(omega, path):
    (path / "proof.omg").write_text(omega)
    run([OMEGA / "target/debug/omega", "--check", "proof.omg"], path,
        OMEGA_LIBRARY_ROOT=str(OMEGA / "source/library"))


def check(claim, lean, omega):
    """Check the two standalone declarations using separate compiler processes."""
    lean_bin = pinned_tools()
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp)
        (path / "Proof.lean").write_text(f"{lean}\n#print axioms {claim.name}\n")
        report = run([lean_bin, "Proof.lean"], path)
        if f"'{claim.name}' does not depend on any axioms" not in report.splitlines():
            raise ValueError(f"unexpected Lean dependencies\n{report}")
        check_omega(omega, path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--claim", type=Path, required=True)
    args = parser.parse_args()
    language = args.source.suffix
    if language not in OTHER:
        parser.error("source must be .lean or .omg")
    claim = Claim.parse(args.claim.read_text())
    source = args.source.read_text()
    result = translate(claim, source, language)
    pair = {language: source, OTHER[language]: result}
    check(claim, pair[".lean"], pair[".omg"])
    sys.stdout.write(result)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.TimeoutExpired, RecursionError) as exc:
        sys.exit(str(exc))
