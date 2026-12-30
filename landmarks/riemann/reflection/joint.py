"""Compare the four routes to all five statements on a common half-plane premise."""
import argparse
import hashlib
import json

from comparison import AXIOMS, PIN, ROOT, assemble, compile_graph, count, verify
from measure import reachable, summarize

ROUTES = {
    "upstream": (False, False),
    "sharedZeta": (False, True),
    "primitive": (True, False),
    "both": (True, True),
}
BASELINES = ["primitive", "both"]
CANDIDATES = ("sharedStrip", "sharedReflection", "direct")


def source(routes):
    names = tuple(routes)
    for name in names:
        if name not in ROUTES:
            raise KeyError(name)
    return assemble(["joint", *names], names)


def reports(routes):
    return [f"'Joint.{name}' depends on axioms: [{', '.join(AXIOMS)}]" for name in routes]


def measure(graph, route, full):
    root = "Joint." + route
    if full:
        summary = summarize(graph, root, AXIOMS)
        if summary["refused"] or set(summary["axioms"]) != set(AXIOMS):
            raise ValueError(f"Unexpected axiom closure for {root}")
        used = reachable(graph, [root])
    else:
        used = set()
        pending = [root]
        while pending:
            name = pending.pop()
            if name in used or name not in graph:
                continue
            used.add(name)
            row = graph[name]
            if row["kind"] == "axiom":
                raise ValueError(f"Unexpected local axiom {name}")
            pending.extend(row["type_refs"] + row["body_refs"] + row["structure_refs"])
    local = {name for name in used if graph[name]["module"] == "Measured"}
    primitive, shared = ROUTES[route]
    for name, required in {
        root: True,
        "DirichletLNonvanishingRightOfHalf": True,
        "DirichletLZerosOnLine": True,
        "PrimitiveDirichletLZerosOnLine": True,
        "RiemannZetaZerosOnLine": True,
        "Transported.reflect_zero": primitive,
        "New.zeros_on_line": not primitive,
        "Transported.from_strip": shared,
        "New.zeta_zeros_on_line": not shared,
    }.items():
        if (name in local) != required:
            raise ValueError(f"Unexpected dependency for {root}: {name}")
    result = {"local": count(graph, local)}
    if full:
        result["full"] = count(graph, used)
    return result


def compare(full):
    text = source(ROUTES)
    graph = compile_graph(text, ["Joint." + name for name in ROUTES], True,
                          local=not full, required_reports=reports(ROUTES))
    return {
        "grh_commit": PIN, "lean_commit": verify.LEAN_COMMIT,
        "mathlib_commit": (ROOT / "mathlib-revision").read_text().strip(),
        "source_sha256": hashlib.sha256(text).hexdigest(),
        "axioms_per_root": AXIOMS,
        "routes": {route: measure(graph, route, full) for route in ROUTES},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="include all imported declarations")
    print(json.dumps(compare(parser.parse_args().full), indent=2))
