"""Save the checked Cantor body from a Psi carrier and replay it in a separate process."""

import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from verify import COMPILER, build_executable, run

SOURCE = ROOT / "mathematics/logic/diagonal/cantor.omg"
# The recursive field makes the record's type mathematical. Its signature
# prefix in the saved carrier includes the definitions preceding the record.
CARRIER = """
data Stamp { case Start; case Next(value: Stamp); }
data CantorEnvelope { marker: Stamp; }
machine envelope(x: CantorEnvelope) ensures |proof|::Identity::<CantorEnvelope>(x, x) { }
"""


def main():
    revision = (ROOT / "omega-revision").read_text().strip()
    if run(["git", "rev-parse", "HEAD"], cwd=COMPILER).strip() != revision:
        raise RuntimeError("Expected the pinned Omega checkout.")
    omega = COMPILER / "target/debug/omega"
    if not omega.is_file():
        raise RuntimeError("Prepare the pinned compiler with verify.py first.")
    receiver = build_executable("cantor", "--locked", "--manifest-path", HERE / "Cargo.toml",
                                "--example", "cantor")
    work = Path(tempfile.mkdtemp(prefix="cantor-", dir=HERE / "target"))
    print(f"Omega {revision}, evidence in {work}", flush=True)
    env = dict(os.environ, OMEGA_LIBRARY_ROOT=str(COMPILER / "source/library"))

    def emit(label, text, expected=(0,)):
        # Omega can also read siblings. Give each specimen its own source root.
        directory = work / label
        directory.mkdir()
        (directory / "main.omg").write_text(text)
        return run(["mbx", "exec", omega, "--emit-psi", work / f"{label}.psi", "main.omg"],
                   cwd=directory, env=env, expected=expected)

    def receive(*args, expected=(0,)):
        return run(["mbx", "exec", receiver, *args], cwd=work, expected=expected)

    source = SOURCE.read_text()
    emit("cantor", source + CARRIER)
    cert = "missing.certificate"
    print(receive("extract", "cantor.psi", cert), end="")
    print(receive("verify", cert), end="")
    print(receive("controls", cert), end="")

    # Each alternative must produce valid Psi before the receiver refuses it.
    prefix, missing = source.split("public let missing")
    header, _ = missing.split("): F = diagonal::<")
    weaker = prefix + "public let missing" + header + "): rows(a, a) -> rows(a, a) -> F = forward(a);\n"
    for label, text in [("bare", source), ("omitted", prefix + CARRIER),
                        ("weaker", weaker + CARRIER)]:
        emit(label, text)
        out = f"{label}.certificate"
        refusal = receive("extract", f"{label}.psi", out, expected=(1,))
        if "no declaration with the exact Cantor target" not in refusal or (work / out).exists():
            raise RuntimeError(f"Unexpected result for {label}: {refusal}")
        print(f"Refused {label}.psi because it has no matching declaration.")

    invalid = source.replace("forward(p, p)", "p") + CARRIER
    refusal = emit("invalid", invalid, expected=(1,))
    if ("declaration `refute`" not in refusal or "TypeMismatch" not in refusal
            or (work / "invalid.psi").exists()):
        raise RuntimeError(f"Unexpected invalid proof result: {refusal}")
    print("Omega refused the invalid refute body before publication.")


if __name__ == "__main__":
    main()
