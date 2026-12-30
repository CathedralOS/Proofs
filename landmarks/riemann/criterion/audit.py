"""Check the compiled reduction, including the premises on the exact joint endpoint."""
from enum import IntEnum
import hashlib

from baseline import PIN
from inputs import ROOT
from measure import graph_from_lines
import verify


class Depth(IntEnum):
    SCALES = 0
    PRIMES = 1
    ANALYTIC = 2
    SYSTEMS = 3

    @property
    def report(self):
        return "reports/" + ("dependencies.json", "primes.json", "analytic.json", "systems.json")[self]

    @property
    def replay_report(self):
        return {Depth.ANALYTIC: "reports/saved.json", Depth.SYSTEMS: "reports/systems-saved.json"}[self]

    @property
    def theorem(self):
        return "Criterion." + ("fromScales", "fromData", "fromArithmetic", "fromSystems")[self]


def check_dependencies(work, lean, depth):
    """Check both types and bodies up to the boundary of the imported Mathlib modules."""
    pnt = depth >= Depth.PRIMES
    analytic = depth >= Depth.ANALYTIC
    systems = depth >= Depth.SYSTEMS
    graph = {}
    modules = ["Background", "Positive"]
    if analytic:
        modules.append("Analytic")
    if systems:
        modules.append("Systems")
    for module in modules:
        raw = verify.run([lean, "-j1", "--run", ROOT / "tools/dependencies/Closure.lean",
                          work, module, "--local"])
        part = graph_from_lines(raw)
        if part.keys() & graph.keys():
            raise RuntimeError("Ambiguous declaration names across modules")
        graph.update(part)
    root = depth.theorem
    todo, reached = [root], set()
    while todo:
        name = todo.pop()
        if name not in graph or name in reached:
            continue
        reached.add(name)
        row = graph[name]
        if row["kind"] == "axiom":
            raise RuntimeError(f"Unexpected local axiom {name}")
        todo.extend(row["type_refs"] + row["body_refs"] + row["structure_refs"])
    required = {"Estimate.integer", "Estimate.available", "Estimate.exponential", "Estimate.remainderBound",
                "Estimate.integerAtScales", "Transported.weighted_sum", "Criterion.fromInteger",
                "New.IntegerEstimate", "New.FloorDifference", "Estimate.oneSided",
                "Estimate.floorDifference", "Estimate.floorSix", "Transported.floor_loss",
                "Estimate.evenClass", "Transported.interpolate", "Criterion.endpoints",
                "New.OneSided", "New.ZeroCriterion", "New.primeRemainder", "New.logDerivMean",
                "New.lambdaKResidueClass", "New.quadTwist", "Criterion.primitive", "OmegaProofs.oddSquare",
                "Transported.common_divides_remainder", "Criterion.common_divides_remainder",
                "Reflection.factors", "Reflection.finiteProduct", "Transported.product_nonzero",
                "Transported.at_index", "Transported.impossible", "Transported.cancel",
                "Transported.separate", "Transported.factor",
                "Transported.change_exponent", "Transported.exclude_zero", "Transported.reflect_zero",
                "Transported.from_strip", "Transported.right_of_half", "Transported.primitive_strip"}
    if pnt:
        required.update({"Transported.clipped_shift", "Transported.weighted_contrast",
                         "Transported.negative_value", "Transported.exclude_fixed",
                         "Transported.contrast", "Transported.weight", "Transported.difference",
                         "Transported.term"})
    if analytic:
        required.update({"Transported.restore", "Transported.count_zero",
                         "Transported.order_zero", "Transported.detect"})
    if systems:
        required.update({"Transported.advance", "Transported.separate_windows", "Transported.cancel_average"})
    if required - reached:
        raise RuntimeError(f"Missing compiled dependencies: {sorted(required - reached)}")
    print(f"Checked {len(reached)} local declarations reachable from {root}.")
    # Require proof edges independently of types. A statement that merely
    # mentions the right name must not pass as use of an Omega proof.
    def bodies(root):
        pending, used = [root], set()
        while pending:
            name = pending.pop()
            if name in graph and name not in used:
                used.add(name)
                pending.extend(graph[name]["body_refs"])
        return used

    path = bodies(root)
    terms = {n for n in required if n.startswith("Transported.")}
    if terms - path:
        raise RuntimeError(f"Missing proof-body dependencies: {sorted(terms - path)}")
    milestones = ["Estimate.exponential", "Estimate.available", "Estimate.remainderBound",
                  "Estimate.integer", "Estimate.floorDifference", "Estimate.oneSided", "Criterion.primitive",
                  "Reflection.factors", "Reflection.strip", "Criterion.endpoints", "Criterion.fromInteger", root]
    if pnt:
        milestones = ["New.LSeries_lambdaKResidueClass_eq_add_logDerivMean",
                      "New.integral_primeRemainder", "New.ofReal_re_logDerivMean_one",
                      "Remainder.localBound", "Remainder.weighted", "Remainder.primeNumber",
                      *milestones[:-1], "Criterion.fromScales", root]
    if analytic:
        milestones = [*milestones[:-1], "Criterion.fromData", "New.nonzero_of_residue",
                      "New.LFunction_ne_zero_of_primeRemainder_le", "New.certifiedZeroCriterion", root]
    if systems:
        milestones = [*milestones[:-1], "Criterion.fromArithmetic", "Construction.available",
                      "Construction.atScale", "Inequality.existsLarge", "Inequality.traceBound",
                      "Inequality.System.selected", "Inequality.comparison",
                      "Inequality.sharp", "Inequality.star", root]
    if set(milestones) - path:
        raise RuntimeError(f"Missing proof milestones: {sorted(set(milestones) - path)}")
    assumptions = {"Estimate.Existence", "Estimate.Star", "Estimate.WeightedPNT", "New.ZeroCriterion"}
    if pnt:
        assumptions.remove("Estimate.WeightedPNT")
    if analytic:
        assumptions.remove("New.ZeroCriterion")
    parameter = "Construction.Context" if systems else "Estimate.Admissible"
    target = {parameter, "RiemannHypothesis", "RiemannZetaZerosOnLine",
              "DirichletLNonvanishingRightOfHalf", "DirichletLZerosOnLine",
              "PrimitiveDirichletLZerosOnLine", "And"}
    if systems:
        target.add("Construction.Support")
        assumptions = {"Inequality.Bounds"}
    actual = set(graph[root]["type_refs"])
    if actual != assumptions | target:
        raise RuntimeError(f"Unexpected endpoint references: {sorted(actual ^ (assumptions | target))}")
    return {
        "root": root,
        "parameter": parameter,
        "open_premises": sorted(actual - target),
        "grh_commit": PIN, "lean_commit": verify.LEAN_COMMIT,
        "mathlib_commit": (ROOT / "mathlib-revision").read_text().strip(),
        "source_sha256": {m: hashlib.sha256((work / f"{m}.lean").read_bytes()).hexdigest()
                          for m in modules},
        "reachable_local_declarations": len(reached),
        "proof_body_dependencies": {
            n: {"local_declarations_including_root": len(bodies(n)),
                "omega_translations": sorted(t for t in bodies(n) if t.startswith("Transported."))}
            for n in milestones},
    }
