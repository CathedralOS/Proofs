"""Translate the determinant height proof from Lean and replay the two-loss bound."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys

from authored import extract_program, interfaces_only
from certificate import ROOT, definitions, verify
from dependent import parse_omega, render
from landmarks import MATHLIB, pinned_mathlib
from module_replay import emit_psi, evidence, extract, tools

HERE = Path(__file__).resolve().parent
EXAMPLE = HERE / "examples/height"
CRITERION = ROOT / "landmarks/riemann/criterion"
COVOLUME = CRITERION.parent / "inequality/covolume"
NATIVE = COVOLUME / "height.omg"
SOURCE = EXAMPLE / "Recovery.lean"
BINDINGS = {"Determinant.recover": "recover_height"}

sys.path[:0] = [str(CRITERION), str(ROOT / "tools/dependencies")]
from inputs import PIN, lines
from covolume import controls


def background():
    imports = [
        "Data.Finsupp.Encodable", "Algebra.Polynomial.Basis",
        "FieldTheory.IsAlgClosed.Classification", "Analysis.Complex.Cardinality",
        "Data.Nat.Factorization.Basic", "Analysis.Complex.Polynomial.Basic",
        "NumberTheory.NumberField.Basic", "RingTheory.Norm.Transitivity",
        "Analysis.CStarAlgebra.Matrix", "LinearAlgebra.Dimension.Constructions",
    ]
    # The remaining lemmas in Costs.lean require a number-field construction.
    completion, _ = (COVOLUME / "Costs.lean").read_text().split("variable [Construction.Fields]")
    return "\n".join([
        *(f"import Mathlib.{name}" for name in imports),
        lines("Lib/General/Geometry/GaloisCovers", 55, 99),
        *((COVOLUME / f"{name}.lean").read_text() for name in ("Orbit", "Formula", "Heights")),
        completion, "end Inequality.Covolume\nend", (EXAMPLE / "Determinant.lean").read_text(),
    ])


def challenge(saved, target):
    template = (EXAMPLE / "Challenge.lean").read_text()
    if template.count("@Determinant.recover") != 1:
        raise ValueError("Expected a single use of the recovery theorem")
    return "\n".join([
        "import HeightCost", (HERE / "Compare.lean").read_text(),
        (HERE / "CompareAuthored.lean").read_text(),
        SOURCE.read_text().removeprefix("import Init.Prelude\n"),
        saved.removeprefix("import Init.Prelude\n"),
        f"run_meta Compare.authored [(`{target}, `Determinant.recover)]",
        template.replace("HeightTrial", "Authored"),
        template.replace("HeightTrial", "Restored").replace("@Determinant.recover", f"@{target}"),
        (EXAMPLE / "Dependencies.lean").read_text().replace("Saved.recovered", target),
    ])


def check_mathlib(work, lean, saved, target):
    command = [lean.with_name("lake"), "env", lean, "-j1", "-R", work]
    env = dict(os.environ, LEAN_PATH=str(work))
    hashes = {}
    for name, text in (("HeightCost", background()), ("Challenge", challenge(saved, target))):
        path = work / f"{name}.lean"
        path.write_text(text)
        report = verify.run([*command, "-o", path.with_suffix(".olean"), path], cwd=MATHLIB, env=env)
        hashes[name] = hashlib.sha256(path.read_bytes()).hexdigest()
        print(f"Checked {name}.lean", flush=True)
    required = {f"matched {target} with Determinant.recover",
                "'Determinant.recover' does not depend on any axioms",
                f"'{target}' does not depend on any axioms"}
    for name in ("Authored.height", "Authored.bound", "Restored.height", "Restored.bound",
                 "Determinant.single_loss_fails"):
        required.add(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]")
    if not required.issubset(report.splitlines()):
        raise ValueError(report)
    print(*(line for line in report.splitlines() if line in required), sep="\n", flush=True)
    altered = work / "ChangedCosts.lean"
    altered.write_text((EXAMPLE / altered.name).read_text())
    refusal = verify.run([*command, altered], cwd=MATHLIB, env=env, expected=(1,))
    if refusal.count("error: Type mismatch") != 2 or refusal.count("Restored.height a") != 2:
        raise ValueError(refusal)
    print("Lean refused omitting the denominator and halving the index cost.", flush=True)
    return hashes


def main(work):
    lean, omega, receiver = tools()
    mathlib = pinned_mathlib()
    original = NATIVE.read_text()
    program = extract_program(lean, work, SOURCE.read_text(), interfaces_only(original), BINDINGS)
    if program != parse_omega(original):
        raise ValueError("The handwritten Lean proof differs from the native Omega applications")
    source = render(program, False)
    controls(source, work)
    record, (_, rows, saved) = extract(lean, receiver, work, NATIVE, source=source)
    # The carrier records source identity. Compare the checked kernel terms themselves.
    prior = json.loads((CRITERION / "reports/covolume.json").read_text())
    native = prior["covolume"][NATIVE.relative_to(ROOT).as_posix()]
    psi = emit_psi(work / "native/main.omg", original)
    recovered = json.loads(definitions.receive(receiver, "module", psi))
    if (prior["root"] != "Criterion.fromCovolume" or "Transported.recover_height" not in prior["omega_translations"]
            or native["source_sha256"] != hashlib.sha256(original.encode()).hexdigest()
            or native["psi_sha256"] != hashlib.sha256(psi.read_bytes()).hexdigest()
            or native["lean_sha256"] != record["lean_sha256"] or recovered != rows):
        raise ValueError("Changed proof or dependencies in the covolume argument")
    row, = rows
    hashes = check_mathlib(work, lean, saved, f'Saved.d{row["index"]}')
    return {"omega": omega, "lean": verify.LEAN_COMMIT, "mathlib": mathlib, "grh": PIN,
            "reference_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
            "generated_sha256": hashes, "native": native, "from_lean": record}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="require the recorded hashes and sizes")
    args = parser.parse_args()
    work = evidence("height-")
    result = main(work)
    (work / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    if args.check and result != json.loads((EXAMPLE / "report.json").read_text()):
        raise SystemExit("Changed height proof or challenge")
    print(f"Matched the native kernel terms in {result['from_lean']['psi_bytes']} bytes of Psi.")
