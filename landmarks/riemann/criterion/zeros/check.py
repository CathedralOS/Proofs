"""Check the zero criterion, its two analytic inputs, and the compiled local dependencies."""
from pathlib import Path
from tempfile import TemporaryDirectory

from replay import HERE, MATHLIB, ROOT, imports, target, assembled
from characters.comparison import integral
from reflection.factors.check import translated
from translate import check_omega, pinned_tools
from measure import graph_from_lines
import verify


def controls(source, work):
    for name, step, wrong in [
        ("restore", "b, vanish), absorb(b)", "b, valid), absorb(b)"),
        ("count_zero", "positive, regular), residue", "regular, positive), residue"),
        ("order_zero", "bound, vanish), lower(order)", "bound, vanish), lower(total)"),
        ("detect", "sum(order), bound(i)", "order(i), bound(i)"),
    ]:
        if source.count(step) != 1:
            raise ValueError(f"Expected one {step}")
        try:
            check_omega(source.replace(step, wrong), work)
        except ValueError as exc:
            if f"declaration `{name}`" in str(exc) and "TypeMismatch" in str(exc):
                continue
            raise
        raise ValueError(f"Omega accepted altered proof of {name}")
    print("Omega rejected all four changes of evidence.", flush=True)


ROOT_THEOREM = "New.certifiedZeroCriterion"
OMEGA = ["Transported." + name for name in ("detect", "count_zero", "order_zero", "restore")]
CHECKS = ["New.nonzero_of_residue", "New.isPolar_primeRemainder", "New.IsPolar.landau",
          "New.exists_entireL_quadTwist_ne_zero", "New.LFunction_ne_zero_of_primeRemainder_le",
          ROOT_THEOREM, "ResidueControls.needRegular", "ResidueControls.needNonzero",
          "ResidueControls.needLower"]


def check_graph(work, lean):
    graph = graph_from_lines(verify.run([lean, "-j1", "--run", ROOT / "tools/dependencies/Closure.lean",
                                         work, "Zeros", "--local"]))
    reached = set()
    pending = [ROOT_THEOREM]
    while pending:
        name = pending.pop()
        if name in reached or name not in graph:
            continue
        reached.add(name)
        row = graph[name]
        if row["kind"] == "axiom":
            raise ValueError(f"Unexpected local axiom {name}")
        pending.extend(row["body_refs"])
    expected = set(OMEGA) | {name for name in CHECKS if name.startswith("New.")}
    expected.update({
        "New.integral_primeRemainder", "New.ofReal_re_logDerivMean_one", "New.zero_density_quadTwist",
        "New.three_lines_bound_of_LFunction_eq_zero", "New.polya_vinogradov",
        "New.sum_sq_thetaSeries_jacobiSym_le", "New.norm_thetaSeries_inv",
        "New.tendsto_logDerivMean_residue", "New.analyticOrderNatAt_entireL_eq_zero_iff",
        "Transported.weighted_contrast", "Transported.negative_value", "Transported.exclude_fixed",
    })
    if expected - reached:
        raise ValueError(f"Missing compiled proof dependencies {sorted(expected - reached)}")
    if graph[ROOT_THEOREM]["type_refs"] != ["New.ZeroCriterion"]:
        raise ValueError("Unexpected criterion type")
    print(f"Checked {len(reached)} reachable local declarations via proof bodies from {ROOT_THEOREM}.")


def main(work):
    lean = pinned_tools()
    verify.lean_toolchain()
    pin = (ROOT / "mathlib-revision").read_text().strip()
    if verify.run(["git", "rev-parse", "HEAD"], cwd=MATHLIB).strip() != pin:
        raise ValueError("Expected the pinned Mathlib checkout")
    source = (HERE / "residue.omg").read_text()
    transport = translated(source, work)
    controls(source, work)
    character = translated((HERE.parent / "characters/twist.omg").read_text(), work)
    module = work / "Zeros.lean"
    module.write_text("\n\n".join([
        imports(), integral(character), target(), assembled(transport),
        (HERE / "Controls.lean").read_text(),
        *(f"#print axioms {name}" for name in OMEGA + CHECKS)
    ]))
    report = verify.run([lean.with_name("lake"), "env", lean, "-j1", "-R", work,
                         "-o", module.with_suffix(".olean"), module], cwd=MATHLIB)
    expected = [f"'{name}' does not depend on any axioms" for name in OMEGA]
    expected.extend(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    for name in CHECKS)
    if not set(expected).issubset(report.splitlines()):
        raise RuntimeError(report)
    print(report, end="")
    check_graph(work, lean)


if __name__ == "__main__":
    with TemporaryDirectory(dir=ROOT / ".out") as directory:
        main(Path(directory))
