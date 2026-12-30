"""Compare sharing the open strip with sharing the reflection step."""
import argparse
import hashlib
import json
import os

import joint
from joint import AXIOMS, HERE, PIN, ROOT, TARGET, compile_graph, count, reports, verify
from measure import reachable

BASELINES = ["primitive", "both"]
CANDIDATES = {
    "sharedStrip": ("Reflection.zeros_on_line h", "Shared.viaStrip h strip"),
    "sharedReflection": ("Shared.strip h", "Shared.zeta h"),
    "direct": ("Direct.strip h", "Direct.zeta h"),
}


def bundle(name):
    strip, zeta = CANDIDATES[name]
    return f"""
theorem Joint.{name} (h : DirichletLNonvanishingRightOfHalf) :
    {TARGET} := by
  have strip : DirichletLZerosOnLine := {strip}
  have zeta : RiemannHypothesis := {zeta}
  exact ⟨zeta, zeta, h, strip, fun N _ χ _ => strip N χ⟩

#print axioms Joint.{name}
"""


def source(routes):
    """Assemble an isolated candidate for resources.sample on a clean module."""
    if all(name in joint.ROUTES for name in routes):
        return joint.source(routes)
    (name,) = routes
    # The 'both' prelude contains both translated proofs and the original
    # reflection adapters. Stop before any of the old zeta specializations.
    base = joint.source(["both"]).decode()
    shared = (HERE / "Shared.lean").read_text()
    if name == "direct":
        prelude, _ = base.split("namespace Reflection", 1)
        body = (HERE / "Direct.lean").read_text()
    elif name == "sharedStrip":
        prelude, _ = base.split("namespace OmegaProofs.Riemann", 1)
        body, _ = shared.split("/-- Share the argument", 1)
        body += "end Shared\n"
    elif name == "sharedReflection":
        prelude, _ = base.split("/-- Right-half-plane nonvanishing restricted", 1)
        prelude += "end Reflection\n"
        head, rest = shared.split("/-- Use the common hypothesis", 1)
        _, tail = rest.split("/-- Share the argument", 1)
        body = head + "/-- Share the argument" + tail
    else:
        raise ValueError(f"Unknown route: {name}")
    return (prelude + "\n" + body + bundle(name)).encode()


def program():
    text = joint.source(BASELINES).decode() + "\n" + (HERE / "Shared.lean").read_text()
    text += "\n" + (HERE / "Direct.lean").read_text()
    for name in CANDIDATES:
        text += bundle(name)
    for name in [*BASELINES, *CANDIDATES]:
        text += f"""
example : DirichletLNonvanishingRightOfHalf →
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := Joint.{name}
"""
    return text.encode()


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
