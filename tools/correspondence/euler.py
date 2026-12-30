"""Replay Euler-factor certificates or extract the whole product proof from Lean."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

from certificate import ROOT, definitions, verify
from dependent import FOUNDATION, declarations, parse_omega, render
from inline import compact
from landmarks import MATHLIB, pinned_mathlib
from lower import lower_extracted
from module_replay import evidence, extract, tools
from translate import check_omega

RIEMANN = ROOT / "landmarks/riemann"
sys.path.insert(0, str(RIEMANN))
from reflection.factors.check import replace_factors, translated

HERE = Path(__file__).resolve().parent
FACTORS = RIEMANN / "reflection/factors"
NATIVE = FACTORS / "product.omg"
LEAN = FACTORS / "Euler.lean"
THEOREMS = {"Euler.separate": "separate", "Euler.impossible": "impossible"}
PRODUCT = HERE / "examples/FiniteProduct.lean"
FULL = {**THEOREMS, "Euler.factor": "factor", "Euler.atIndex": "at_index",
        "Euler.productNonzero": "product_nonzero"}


def product_source():
    header, body = PRODUCT.read_text().split("\n", 1)
    if header != "import Euler":
        raise ValueError("Expected the single-factor theorem as the only import")
    return LEAN.read_text() + body


def interfaces_only():
    """Erase all Omega bodies before translating in the Lean-first direction."""
    return FOUNDATION + "\n" + "\n".join(
        f"{sig.omega} ?;" for sig, _ in declarations(NATIVE.read_text()))


def from_lean(lean, work, source, interfaces, *, theorems=THEOREMS):
    # Read signatures only. The proof arguments are extracted from Lean by position.
    signatures = {sig.name: sig for sig, _ in declarations(interfaces)}
    header, body = source.split("\n", 1)
    if header != "import Init.Prelude":
        raise ValueError("Unexpected Euler imports")
    module = [(HERE / "Extract.lean").read_text(), body, "open Euler"]
    for theorem, name in theorems.items():
        sig = signatures[name]
        read = "extractValue" if sig.lean.startswith("def ") else "extract"
        module.extend([f"example : {sig.lean_type} := @{theorem}",
                       f"run_meta ReadProof.{read} `{theorem} {len(sig.variables)}"])
    path = work / "Source.lean"
    path.write_text("\n".join(module))
    report = verify.run([lean, "-j1", path], cwd=work)
    program = lower_extracted(report, theorems, signatures)
    if parse_omega(render(program, False)) != program:
        raise ValueError("Serialization changed the proof applications")
    return program


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def route(work, lean, receiver, source):
    work.mkdir()
    record, (program, rows, saved) = extract(lean, receiver, work, NATIVE, source=source)
    if record["independent_targets"] != ["impossible"]:
        raise ValueError("Expected the independent Euler-factor target")
    cert = work / "product_nonzero/impossible.certificate"
    definitions.receive(receiver, "impossible", "verify", cert)
    print(definitions.receive(receiver, "impossible", "controls", cert), end="", flush=True)
    prefix = json.loads(definitions.receive(receiver, "impossible", "terms", cert))
    names = {decl.signature.name: f'Saved.d{row["index"]}'
             for decl, row in zip(program, rows, strict=True)}
    if names["impossible"] != f'Saved.d{prefix[-1]["index"]}' or rows[:len(prefix)] != prefix:
        raise ValueError("The verified certificate was not the exact caller prefix")
    stats = {
        "definitions": record["definitions"][:len(prefix)],
        "canonical_prefix_bytes": len(render(program[:len(prefix)], False).encode()),
        "certificate_bytes": cert.stat().st_size,
        "certificate_sha256": digest(cert),
        "module_sha256": record["source_sha256"],
        "saved_lean_sha256": record["lean_sha256"],
    }
    print(work.name, stats["definitions"], stats["certificate_bytes"], "certificate bytes", flush=True)
    return stats, names, saved, record


def caller(work, lean, names, saved, *, full=False):
    # Compile from the saved module, preserving the Mathlib proofs and their signatures.
    header, body = (FACTORS.parent / "Primitive.lean").read_text().split("\n", 1)
    primitive = translated((FACTORS.parent / "primitive.omg").read_text(), work)
    product = names["product_nonzero"]
    concrete = replace_factors(body)
    if concrete.count("Transported.product_nonzero") != 1:
        raise ValueError("Expected a single product application")
    compared = FULL if full else THEOREMS
    pairs = ", ".join(f"(`{names[target]}, `{theorem})" for theorem, target in compared.items())
    proof_edges = [
        ("Reflection.strip", "Reflection.factors"),
        ("Reflection.factors", "Reflection.finiteProduct"),
        ("Reflection.finiteProduct", product),
        (product, names["impossible"]),
        (names["impossible"], names["separate"]),
    ]
    source = product_source() if full else LEAN.read_text()
    if full:
        # Use the same ordinary Finset statement on the handwritten and restored sides.
        finite, _ = (FACTORS / "Factors.lean").read_text().split("theorem factors ", 1)
        direct = finite.replace("Transported.product_nonzero", "@Euler.productNonzero")
        source += f"\nnamespace Authored\n{direct}\nend Authored\n#print axioms Authored.finiteProduct\n"
        proof_edges.extend([
            ("Authored.finiteProduct", "Euler.productNonzero"),
            ("Authored.finiteProduct", "Finset.prod_induction"),
            ("Reflection.finiteProduct", "Finset.prod_induction"),
            (product, names["factor"]), (product, names["at_index"]),
            (names["at_index"], names["factor"]),
        ])
    edges = ", ".join(f"(``{a}, ``{b})" for a, b in proof_edges)
    path = work / "Euler.lean"
    path.write_text("\n".join([
        header, (HERE / "Compare.lean").read_text(), (HERE / "CompareAuthored.lean").read_text(),
        source.removeprefix("import Init.Prelude\n"),
        saved.removeprefix("import Init.Prelude\n"), f"run_meta Compare.authored [{pairs}]",
        primitive, concrete.replace("Transported.product_nonzero", product),
        f"""open Lean in
run_cmd do
  for (source, dependency) in [{edges}] do
    let some proof := (← getConstInfo source).value? (allowOpaque := true)
      | throwError "missing body"
    unless proof.getUsedConstantsAsSet.contains dependency do
      throwError "missing edge from {{source}} to {{dependency}}"
#print axioms Reflection.strip
""",
    ]))
    log = verify.run([lean.with_name("lake"), "env", lean, "-j1", path], cwd=MATHLIB)
    expected = [f"matched {names[target]} with {theorem}" for theorem, target in compared.items()]
    if full:
        expected.append("'Authored.finiteProduct' depends on axioms: [propext, Classical.choice, Quot.sound]")
    expected.extend(f"'Reflection.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    for name in ("finiteProduct", "factors", "strip"))
    if not set(expected).issubset(log.splitlines()):
        raise RuntimeError(log)
    print(*expected, sep="\n", flush=True)
    return digest(path)


def product(work):
    lean, omega_pin, receiver = tools()
    mathlib_pin = pinned_mathlib()
    program = from_lean(lean, work, product_source(), interfaces_only(), theorems=FULL)
    source = render(program, False)
    if [d.signature.name for d in program] != list(FULL.values()):
        raise ValueError("Expected exactly the five authored definitions")
    for name, step, wrong in (("at_index", "growth(i, chosen)", "bound(i, chosen)"),
                              ("product_nonzero", "closed, unit_nz,", "closed, bottom,")):
        if source.count(step) != 1:
            raise ValueError(f"Expected one use of {step}")
        damaged = work / f"invalid_{name}"
        damaged.mkdir()
        try:
            check_omega(source.replace(step, wrong), damaged)
        except ValueError as exc:
            if f"declaration `{name}`" in str(exc) and "TypeMismatch" in str(exc):
                continue
            raise
        raise ValueError(f"Omega accepted changed {name} evidence")
    print("Omega refused the wrong growth proof and the wrong induction base.", flush=True)
    stats, names, saved, record = route(work / "from_lean", lean, receiver, source)
    earlier = json.loads((HERE / "examples/euler.json").read_text())["routes"]["from_lean"]
    if stats != earlier:
        raise ValueError("The fully extracted module differs from the earlier mixed route")
    return {
        "omega": omega_pin, "lean": verify.LEAN_COMMIT, "mathlib": mathlib_pin,
        "reference_sha256": digest(LEAN), "product_sha256": digest(PRODUCT),
        "module": record, "caller_sha256": caller(work, lean, names, saved, full=True),
    }


def main(work):
    lean, omega_pin, receiver = tools()
    mathlib_pin = pinned_mathlib()

    source = NATIVE.read_text()
    translated_prefix = from_lean(lean, work, LEAN.read_text(), source)
    original = parse_omega(source)
    length = len(parse_omega(definitions.EXAMPLES["impossible"].slice("impossible")))
    if translated_prefix[-1].signature != original[length - 1].signature:
        raise ValueError("The translated interface changed")
    replacement = translated_prefix + original[length:]
    alternate = render(replacement, False)
    if parse_omega(alternate) != replacement:
        raise ValueError("The caller changed")
    native, _, _, _ = route(work / "native", lean, receiver, source)
    reduced = compact(original, keep=("impossible",))
    changed = []
    for before, after in zip(reduced, replacement, strict=True):
        if before.signature != after.signature:
            raise ValueError("The compact and Lean routes must expose identical interfaces")
        if before.body != after.body:
            changed.append(before.signature.name)
    if changed != ["impossible"]:
        raise ValueError(f"Expected only the cancellation chain to differ, got {changed}")
    inlined, _, _, _ = route(work / "inlined", lean, receiver, render(reduced, False))
    extracted, names, saved, _ = route(work / "from_lean", lean, receiver, alternate)
    if len({r["certificate_sha256"] for r in (native, inlined, extracted)}) != 3:
        raise ValueError("Expected three different proofs")
    return {
        "omega": omega_pin, "lean": verify.LEAN_COMMIT, "mathlib": mathlib_pin,
        "reference_sha256": digest(LEAN),
        "routes": {"native": native, "inlined": inlined, "from_lean": extracted},
        "caller_sha256": caller(work, lean, names, saved),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--product", action="store_true", help="extract all five definitions from Lean")
    parser.add_argument("--check", action="store_true", help="require the recorded sizes and hashes")
    args = parser.parse_args()
    work = evidence("euler-")
    report = product(work) if args.product else main(work)
    (work / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    if args.check:
        expected = HERE / ("examples/product.json" if args.product else "examples/euler.json")
        if report != json.loads(expected.read_text()):
            raise ValueError(f"Round trip differs from {expected}. See {work / 'report.json'}")
        print("The recorded sizes and hashes match.")
