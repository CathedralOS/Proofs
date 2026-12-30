"""Recover a complete Omega module from Psi and check its Lean interpretation."""
import hashlib
import json
import os
from pathlib import Path
import tempfile

from certificate import compare, definitions, parse_omega, verify
from translate import ROOT, pinned_tools


def evidence(prefix):
    target = ROOT / "receiver/target"
    target.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix=prefix, dir=target))
    print(f"Evidence in {work}", flush=True)
    return work


def tools():
    lean = pinned_tools()
    verify.lean_toolchain()
    pin = (ROOT / "omega-revision").read_text().strip()
    if verify.run(["git", "rev-parse", "HEAD"], cwd=verify.COMPILER).strip() != pin:
        raise ValueError("Expected the pinned Omega checkout")
    receiver = verify.build_executable("definitions", "--locked", "--manifest-path",
                                       ROOT / "receiver/Cargo.toml", "--example", "definitions")
    return lean, pin, receiver


def emit_psi(path, source):
    """Emit one source root with the extra carrier used by the definition receiver."""
    path.parent.mkdir()
    artifact = path.with_name("proof.psi")
    path.write_text(source + definitions.CARRIER)
    omega = verify.COMPILER / "target/debug/omega"
    verify.run(["mbx", "exec", omega, "--emit-psi", artifact, path.name], cwd=path.parent,
               env=dict(os.environ, OMEGA_LIBRARY_ROOT=str(verify.COMPILER / "source/library")))
    return artifact


def extract(lean, receiver, work, path, *, source=None):
    if source is None:
        source = path.read_text()
    program = parse_omega(source)
    name = program[-1].signature.name
    directory = work / name
    artifact = emit_psi(directory / "main.omg", source)
    rows = json.loads(definitions.receive(receiver, "module", artifact))
    saved = compare(lean, rows, source, name)
    (directory / "Saved.lean").write_text(saved)
    # Cross-check the prefix for each independently specified target in this module.
    targets = []
    for target, example in definitions.EXAMPLES.items():
        if example.path != path.relative_to(ROOT).as_posix():
            continue
        cert = directory / f"{target}.certificate"
        definitions.receive(receiver, target, "extract", artifact, cert)
        checked = json.loads(definitions.receive(receiver, target, "terms", cert))
        if checked != rows[:len(checked)]:
            raise ValueError(f"Inconsistent independent proof of {target}")
        targets.append(target)
    print(f"Checked {path.relative_to(ROOT)} ({len(rows)})", flush=True)
    record = {
        "definitions": [d.signature.name for d in program],
        "independent_targets": targets,
        "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
        "psi_sha256": hashlib.sha256(artifact.read_bytes()).hexdigest(),
        "psi_bytes": artifact.stat().st_size,
        "lean_sha256": hashlib.sha256(saved.encode()).hexdigest(),
    }
    return record, (program, rows, saved)
