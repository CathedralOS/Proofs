"""Look up proof sources and configured checks without invoking a compiler."""
from collections.abc import Iterable
import shlex

from .model import Port


def matching_names(ports: Iterable[Port], query: str | None = None) -> list[str]:
    if query is None:
        return sorted(port.name for port in ports)
    needle = query.strip().casefold()
    matches = []
    for port in ports:
        fields = (
            port.name, port.lean_declaration, port.mathlib_module, port.inventory_module,
            port.omega_path.as_posix(), port.lean_path.as_posix(),
            *(path.as_posix() for path in port.dependency_paths),
            port.execution_path.as_posix() if port.execution_path else "",
        )
        if any(needle in field.casefold() for field in fields):
            matches.append(port.name)
    return sorted(matches)


def describe(port: Port) -> str:
    """Describe planned checks. The evidence of a run lives in report.json."""
    lines = [port.name, f"  Omega     {port.omega_path.as_posix()}"]
    for dependency in port.dependency_paths:
        lines.append(f"  Import    {dependency.as_posix()}")
    lines.extend([f"  Lean      {port.lean_path.as_posix()}",
                  f"  Theorem   {port.lean_declaration}"])
    if port.mathlib_module:
        lines.append(f"  Mathlib   {port.mathlib_module}")
    if port.local_reference:
        lines.append("  Reference local")
    if port.execution_path:
        lines.append(f"  Execute   {port.execution_path.as_posix()}")
    checks = ["Lean", "Omega", "negative controls"]
    if port.execution_path:
        checks.append("Psi execution")
    if port.replay:
        checks.append("saved proof replay")
    lines.extend(["  Checks    " + ", ".join(checks), "", f"python -B verify.py --port {shlex.quote(port.name)}"])
    return "\n".join(lines)
