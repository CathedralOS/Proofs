"""Index a successful verification run alongside the evidence it produced."""
import hashlib
import json


def digest(path):
    checksum = hashlib.sha256()
    with path.open("rb") as stream:
        for data in iter(lambda: stream.read(1024 * 1024), b""):
            checksum.update(data)
    return checksum.hexdigest()


def record_run(root, out, ports, lean, omega, mathlib, full):
    """Called after all requested checks, including receiver integrity checks."""
    inputs = {}
    results = []

    def source(path):
        name = path.relative_to(root).as_posix()
        if name not in inputs:
            inputs[name] = digest(path)
        return name

    for port in sorted(ports, key=lambda p: p.name):
        directory = out / port.name
        folder = root / "mathematics" / (port.source_directory or port.name)
        row = {
            "name": port.name,
            "reference": source(root / "lean" / (port.lean_file + ".lean")),
            "reference_kind": "local" if port.local_reference else "upstream",
            "source": source(folder / port.source_name),
            "imports": [source(folder / name) for name in port.source_dependencies],
            "refusals": len(list(directory.glob("negative-*/omega-refusal.log"))),
            "executed": port.replay or port.run_source,
            "replayed": port.replay,
        }
        if port.replay and not port.run_source:
            row["caller"] = source(folder / port.saved_caller)
        if row["executed"]:
            row["artifact_sha256"] = digest(directory / "theorem.psi")
        results.append(row)

    report = {
        "lean": lean, "omega": omega, "mathlib": mathlib,
        "cross_artifact_substitutions": full,
        "inputs_sha256": inputs, "ports": results,
    }
    # A partial or failed run must never have a finished index.
    staging = out / "report.tmp"
    staging.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    staging.replace(out / "report.json")
