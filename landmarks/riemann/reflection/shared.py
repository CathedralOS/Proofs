"""Compare sharing the open strip with sharing the reflection step."""
import argparse
import hashlib
import json
import os

import joint
from comparison import assemble
from joint import AXIOMS, BASELINES, CANDIDATES, PIN, ROOT, compile_graph, count, reports, verify
from measure import reachable


def source(routes):
    """Assemble an isolated candidate for resources.sample on a clean module."""
    routes = tuple(routes)
    if all(name in joint.ROUTES for name in routes):
        return joint.source(routes)
    (name,) = routes
    if name not in CANDIDATES:
        raise ValueError(f"Unknown route: {name}")
    return assemble([name])


def program():
    return assemble(["program"])


def closure(graph, name, full):
    root = "Joint." + name
    if full:
        return reachable(graph, [root])
    used, pending = set(), [root]
    while pending:
        current = pending.pop()
        if current in used or current not in graph:
            continue
        used.add(current)
        row = graph[current]
        pending.extend(row["type_refs"] + row["body_refs"] + row["structure_refs"])
    return used


def compare(full):
    os.environ["LEAN_NUM_THREADS"] = "1"
    text = program()
    names = [*BASELINES, *CANDIDATES]
    graph = compile_graph(text, ["Joint." + name for name in names], True,
                          local=not full, required_reports=reports(names))
    closures = {name: closure(graph, name, full) for name in names}
    result = {}
    for name, used in closures.items():
        local = {n for n in used if graph[n]["module"] == "Measured"}
        for dependency, required in {
            "DirichletLNonvanishingRightOfHalf": True,
            "DirichletLZerosOnLine": True,
            "PrimitiveDirichletLZerosOnLine": True,
            "RiemannZetaZerosOnLine": True,
            "Transported.reflect_zero": True,
            "Transported.from_strip": name in {"both", "sharedStrip"},
            "New.zeta_zeros_on_line": name == "primitive",
            "Shared.viaStrip": name == "sharedStrip",
            "Shared.line": name == "sharedReflection",
            "Direct.line": name == "direct",
            "Direct.factors": name == "direct",
        }.items():
            if (dependency in local) != required:
                raise ValueError(f"Unexpected dependency for {name}: {dependency}")
        if any(graph[n]["kind"] == "axiom" for n in local):
            raise ValueError(f"Unexpected local axiom in {name}")
        result[name] = {"local": count(graph, local)}
        if full:
            axioms = {n for n in used if graph[n]["kind"] == "axiom"}
            if axioms != set(AXIOMS):
                raise ValueError(f"Unexpected axioms for {name}: {axioms}")
            result[name]["full"] = count(graph, used)
    report = {
        "grh_commit": PIN, "lean_commit": verify.LEAN_COMMIT,
        "mathlib_commit": (ROOT / "mathlib-revision").read_text().strip(),
        "source_sha256": hashlib.sha256(text).hexdigest(),
        "axioms_per_root": AXIOMS, "routes": result,
    }
    if full:
        boundary = "DirichletCharacter.LFunction_ne_zero_of_one_le_re"
        extra = closures["both"] - closures["primitive"]
        report["unique_to_both_vs_primitive"] = count(graph, extra)
        report["of_which_closed_half_plane"] = count(graph, extra & reachable(graph, [boundary]))
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="include transitive imported dependencies")
    print(json.dumps(compare(parser.parse_args().full), indent=2))
