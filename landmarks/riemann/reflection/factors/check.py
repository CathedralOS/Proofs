"""Check the general product proof and use it in the unchanged strip argument."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
BRIDGE = ROOT / "tools/correspondence"
sys.path[:0] = [str(ROOT), str(BRIDGE)]

import verify
from dependent import parse_lean, parse_omega, render
from landmarks import MATHLIB
from lower import Lowering
from translate import check_omega, pinned_tools


def translated(source, work):
    program = parse_omega(source)
    lean = render(program, True)
    back = parse_lean(lean, [d.signature for d in program])
    restored = render(back, False)
    if back != program or parse_omega(restored) != program:
        raise ValueError("Translation changed the proof")
    check_omega(source, work)
    check_omega(restored, work)
    return lean.removeprefix("import Init.Prelude\n")


def reverse_cancel(lean, work, declaration):
    # Read a human-written Lean proof. Only the interface comes from Omega.
    sig = declaration.signature
    reference = (HERE / "Cancel.lean").read_text().removeprefix("import Init.Prelude\n")
    module = work / "Cancel.lean"
    module.write_text("\n".join([
        (BRIDGE / "Extract.lean").read_text(), reference,
        f"example : {sig.lean_type} := @Cancellation.cancel",
        f"run_meta ReadProof.extract `Cancellation.cancel {len(sig.variables)}",
    ]))
    report = verify.run([lean, "-j1", module], cwd=work)
    prefix = "proof-term Cancellation.cancel "
    tree, = [json.loads(line[len(prefix):]) for line in report.splitlines() if line.startswith(prefix)]
    lowering = Lowering()
    lowering.theorem("Cancellation.cancel", sig, tree)
    extracted = render(lowering.program, False)
    if parse_omega(extracted) != (declaration,):
        raise ValueError("The two cancellation proofs have different applications")
    check_omega(extracted, work)
    print("The handwritten cancellation proof reconstructs the same Omega term.", flush=True)


def omega_controls(source, work):
    for name, step, wrong in [
        ("cancel", "right_unit(a)", "left_unit(a)"),
        ("impossible", "grows, bottom)", "grows, bounded)"),
        ("at_index", "growth(i, chosen)", "bound(i, chosen)"),
        ("product_nonzero", "nz, closed, unit_nz,", "nz, closed, bottom,"),
    ]:
        if source.count(step) != 1:
            raise ValueError(f"Expected a single {step}")
        try:
            check_omega(source.replace(step, wrong), work)
        except ValueError as exc:
            if f"declaration `{name}`" in str(exc) and "TypeMismatch" in str(exc):
                continue
            raise
        raise ValueError(f"Omega accepted the altered proof of {name}")
    print("Omega rejected all four changes of evidence.", flush=True)


def replace_factors(body):
    """Substitute the proof in memory and preserve the original interface and caller."""
    adapter = (HERE / "Factors.lean").read_text()
    marker = "theorem factors "
    before, old = body.split(marker)
    signature, proof = old.split(":= by", 1)
    if adapter.split(marker)[1].split(":= by", 1)[0] != signature:
        raise ValueError("The factors statement changed")
    _, after = proof.split("\n\n", 1)
    if not after.startswith("/-- Right-half-plane"):
        raise ValueError("Could not isolate the original factors proof")
    return before.rsplit("/--", 1)[0] + adapter + "\n" + after


def main(work):
    lean = pinned_tools()
    verify.lean_toolchain()
    pin = (ROOT / "mathlib-revision").read_text().strip()
    if verify.run(["git", "rev-parse", "HEAD"], cwd=MATHLIB).strip() != pin:
        raise ValueError("Expected the pinned Mathlib checkout")
    source = (HERE / "product.omg").read_text()
    declarations = {d.signature.name: d for d in parse_omega(source)}
    reverse_cancel(lean, work, declarations["cancel"])
    product = translated(source, work)
    omega_controls(source, work)
    primitive = translated((HERE.parent / "primitive.omg").read_text(), work)
    header, body = (HERE.parent / "Primitive.lean").read_text().split("\n", 1)
    names = [f"Transported.{name}" for name in declarations] + ["Transported.reflect_zero"]
    module = work / "Challenge.lean"
    module.write_text("\n".join([
        header, "import Lean.Util.FoldConsts", product, primitive, replace_factors(body),
        (HERE / "Controls.lean").read_text(), *(f"#print axioms {name}" for name in names),
    ]))
    report = verify.run([lean.with_name("lake"), "env", lean, "-j1", module], cwd=MATHLIB)
    expected = [f"'{name}' does not depend on any axioms" for name in names]
    for name in ["Reflection.finiteProduct", "Reflection.factors", "Reflection.strip",
                 "FactorControls.boundary", "FactorControls.needInverse"]:
        expected.append(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]")
    if not set(expected).issubset(report.splitlines()):
        raise RuntimeError(report)
    print(report, end="")


if __name__ == "__main__":
    with TemporaryDirectory() as temp:
        main(Path(temp))
