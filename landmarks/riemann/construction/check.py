"""Check eventual scale availability from pinned sources and compiled proof dependencies."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from replay import HERE, ROOT, MATHLIB, assembled, imports
from tauberian.pnt import background
from reflection.factors.check import translated
from translate import check_omega, pinned_tools
from measure import graph_from_lines
import verify


OMEGA = ("Transported.advance", "Transported.separate_windows")
THEOREMS = (
    "New.exists_prime_modEq_one_log_mem",
    "New.Parameters.exists_isSparse_of_ranks",
    "Construction.levels", "Construction.available", "Construction.existence",
    "ConstructionControls.needGap", "ConstructionControls.needSupport",
)


def controls(source, work):
    for name, step, wrong in (
        ("advance", "successor(d, i)", "successor(i, d)"),
        ("separate_windows", "increasing(add(i, one), j, apart)", "increasing(i, j, apart)"),
        ("separate_windows", "shift(w, d, add(a, mul(d, i)), gap)", "shift(d, w, add(a, mul(d, i)), gap)"),
    ):
        if source.count(step) != 1:
            raise ValueError(f"Expected one {step}")
        try:
            check_omega(source.replace(step, wrong), work)
        except ValueError as exc:
            if f"declaration `{name}`" in str(exc) and "TypeMismatch" in str(exc):
                continue
            raise
        raise ValueError(f"Omega accepted an altered proof of {name}")
    print("Omega rejected all three changes of evidence.", flush=True)


def check_graph(work, lean):
    graph = graph_from_lines(verify.run([lean, "-j1", "--run", ROOT / "tools/dependencies/Closure.lean",
                                         work, "Construction", "--local"]))
    reached = set()
    pending = ["Construction.existence"]
    while pending:
        name = pending.pop()
        if name in reached or name not in graph:
            continue
        reached.add(name)
        row = graph[name]
        if row["kind"] == "axiom":
            raise ValueError(f"Unexpected local axiom {name}")
        pending.extend(row["body_refs"])
    expected = set(OMEGA) | {name for name in THEOREMS if not name.startswith("ConstructionControls.")}
    expected.update({
        "Construction.atScale", "Construction.principalPair", "Construction.disjoint",
        "New.Parameters.exists_eventually_isLargeScale", "New.exists_isLeast_two_pow_three_pow",
        "New.exists_isLeast_dvd_log_log_mem_Icc", "New.exists_three_term_free",
        "New.Parameters.exists_orderOf_placeClass_eq", "New.Parameters.exists_isSparse",
        "New.eventually_norm_logDeriv_entireL_le_near_one", "New.hasSum_residueClass_one",
    })
    if expected - reached:
        raise ValueError(f"Missing compiled proof dependencies {sorted(expected - reached)}")
    if "Construction.Support" not in graph["Construction.available"]["type_refs"]:
        raise ValueError("Expected the same support in the availability proof")
    print(f"Reached {len(reached)} local declarations via proof bodies from Construction.existence.")


def check(work, lean):
    source = (HERE / "windows.omg").read_text()
    transport = translated(source, work)
    controls(source, work)
    module = work / "Construction.lean"
    module.write_text("\n\n".join([
        "import Background", imports(), assembled(transport), (HERE / "Controls.lean").read_text(),
        *(f"#print axioms {name}" for name in OMEGA + THEOREMS)
    ]))
    log = verify.run([lean.with_name("lake"), "env", lean, "-j1", "-R", work,
                      "-o", module.with_suffix(".olean"), module], cwd=MATHLIB,
                     env=dict(os.environ, LEAN_PATH=str(work)))
    expected = [f"'{name}' does not depend on any axioms" for name in OMEGA]
    expected.extend(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    for name in THEOREMS)
    if not set(expected).issubset(log.splitlines()):
        raise RuntimeError(log)
    print(log, end="")
    check_graph(work, lean)


def main(work):
    lean = pinned_tools()
    verify.lean_toolchain()
    pin = (ROOT / "mathlib-revision").read_text().strip()
    if verify.run(["git", "rev-parse", "HEAD"], cwd=MATHLIB).strip() != pin:
        raise ValueError("Expected the pinned Mathlib checkout")
    module = work / "Background.lean"
    module.write_text(background(work))
    verify.run([lean.with_name("lake"), "env", lean, "-j1", "-R", work,
                "-o", module.with_suffix(".olean"), module], cwd=MATHLIB)
    check(work, lean)


if __name__ == "__main__":
    with TemporaryDirectory(dir=ROOT / ".out") as directory:
        main(Path(directory))
