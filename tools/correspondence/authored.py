"""Read checked Lean declarations against an Omega interface, preserving all applications."""
from pathlib import Path

from certificate import verify
from dependent import FOUNDATION, declarations, parse_lean, parse_omega, render
from lower import lower_extracted


def interfaces_only(source):
    """Redact the supplied Omega bodies before giving the declarations to the reader."""
    return FOUNDATION + "\n" + "\n".join(f"{sig.omega} ?;" for sig, _ in declarations(source))


def extract_program(lean, work, source, interfaces, bindings, *, namespace=None):
    """Read Lean names in dependency order. Data definitions may occur in later types."""
    signatures = {sig.name: sig for sig, _ in declarations(interfaces)}
    header, body = source.split("\n", 1)
    if header != "import Init.Prelude":
        raise ValueError("Expected a Lean prelude module")
    module = [Path(__file__).with_name("Extract.lean").read_text(), body]
    if namespace:
        module.append(f"open {namespace}")
    for name, interface in bindings.items():
        sig = signatures[interface]
        read = "extractValue" if sig.lean.startswith("def ") else "extract"
        module.extend([f"example : {sig.lean_type} := @{name}",
                       f"run_meta ReadProof.{read} `{name} {len(sig.variables)}"])
    path = work / "Source.lean"
    path.write_text("\n".join(module))
    report = verify.run([lean, "-j1", path], cwd=work)
    program = lower_extracted(report, bindings, signatures)
    if parse_omega(render(program, False)) != program:
        raise ValueError("Omega serialization changed the proof applications")
    if parse_lean(render(program, True), [d.signature for d in program]) != program:
        raise ValueError("Lean serialization changed the proof applications")
    return program
