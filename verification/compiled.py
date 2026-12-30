"""Read Lean statements emitted as JSON lines by the reference modules."""
import json
from functools import lru_cache


@lru_cache(maxsize=2)
def compiled_statements(report):
    by_name = {}
    for line in report.splitlines():
        row = json.loads(line)
        name = row["name"]
        if name in by_name:
            raise RuntimeError(f"Duplicate compiled Lean statement for {name}")
        by_name[name] = row
    return by_name


def compiled_statement(port, report):
    row = compiled_statements(report).get(port.name)
    if row is None or tuple(row["axioms"]) != port.axiom_dependencies:
        raise RuntimeError(f"Missing Lean statement or unexpected axioms for {port.name}: {row}")
    return row
