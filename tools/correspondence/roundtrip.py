"""Check the two routes to Cantor through saved Omega certificates."""
import argparse
import hashlib
import json
from pathlib import Path

from certificate import ROOT, compare, definitions, verify
from dependent import render
from from_lean import SOURCES, extract
from landmarks import EXAMPLES, MATHLIB, challenge_source
from module_replay import emit_psi, evidence, tools


def check_route(directory, source, receiver, lean):
    path = directory / "proof.omg"
    artifact = emit_psi(path, source)
    certificate = directory / "missing.certificate"
    definitions.receive(receiver, "missing", "extract", artifact, certificate)
    definitions.receive(receiver, "missing", "verify", certificate)
    rows = json.loads(definitions.receive(receiver, "missing", "terms", certificate))
    # The returned module is generated from the certificate alone.
    saved = compare(lean, rows, source, "missing")
    (directory / "Saved.lean").write_text(saved)
    caller = challenge_source("cantor", saved).replace("Transported.missing", f'Saved.d{rows[-1]["index"]}')
    challenge = directory / "Cantor.lean"
    challenge.write_text(caller)
    output = verify.run([lean.with_name("lake"), "env", lean, "-j1", challenge], cwd=MATHLIB)
    if "'OmegaProofs.Cantor.transportedCantor' does not depend on any axioms" not in output.splitlines():
        raise ValueError(output)
    return {
        "source_bytes": len(source.encode()),
        "reachable_definitions": len(rows),
        "certificate_bytes": certificate.stat().st_size,
        "certificate_sha256": hashlib.sha256(certificate.read_bytes()).hexdigest(),
        "files": {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                  for p in (path, artifact, directory / "Saved.lean", challenge)},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="also require the recorded file hashes")
    args = parser.parse_args()
    lean, omega_pin, receiver = tools()
    work = evidence("roundtrip-")
    reference = SOURCES["cantor"].read_text()
    lifted = render(extract("cantor", reference), False)
    routes = {"native": EXAMPLES["cantor"].read_text(), "from_lean": lifted}
    report = {
        "omega": omega_pin,
        "lean": verify.LEAN_COMMIT,
        "mathlib": (ROOT / "mathlib-revision").read_text().strip(),
        "reference_sha256": hashlib.sha256(reference.encode()).hexdigest(),
        "routes": {},
    }
    for name, source in routes.items():
        result = check_route(work / name, source, receiver, lean)
        report["routes"][name] = result
        print(name, result["reachable_definitions"], "definitions,",
              result["certificate_bytes"], "certificate bytes", flush=True)
    if len({r["certificate_sha256"] for r in report["routes"].values()}) != len(routes):
        raise ValueError("Expected distinct proof artifacts")
    (work / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    if args.check:
        expected = Path(__file__).parent / "examples/cantor.json"
        if report != json.loads(expected.read_text()):
            raise ValueError(f"Round trip differs from {expected}. Compare {work / 'report.json'}")
        print("Both routes match the recorded artifact hashes.")


if __name__ == "__main__":
    main()
