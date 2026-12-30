"""Use the transported Omega avoidance lemma inside the Lean proof for S³."""
import hashlib
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from check import change, verify
from inventory import ADAPTER, REVISIONS, checkout

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools" / "correspondence"))
from dependent import parse_lean, parse_omega, render

REFERENCE = "DifferentialGeometry/Topology/Sphere/SphereSimplyConnected.lean"


def transport(omega, name="avoid", mutation=("same(piece(index), inside)", "inside"), *, directory=HERE):
    filename = f"{name}.omg"
    source = (directory / filename).read_text(encoding="utf-8")
    declarations = parse_omega(source)
    lean = render(declarations, True)
    restored = parse_lean(lean, [d.signature for d in declarations])
    rebuilt = render(restored, False)
    if declarations != restored or declarations != parse_omega(rebuilt):
        raise RuntimeError(f"Round trip changed the proof of {name}")
    env = dict(os.environ, OMEGA_LIBRARY_ROOT=str(verify.COMPILER / "source/library"))
    bad = change(source, *mutation)
    for text in (source, rebuilt, bad):
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, filename).write_text(text, encoding="utf-8")
            output = verify.run(["mbx", "exec", omega, "--check", filename], cwd=tmp,
                                env=env, expected=(1,) if text == bad else (0,))
        if text == bad:
            if f"mathematical declaration `{name}`" not in output or "ArgumentTypeMismatch" not in output:
                raise RuntimeError(output)
        elif "compiled " not in output:
            raise RuntimeError(output)
    print(f"Omega checked both forms of {name} and rejected its mutation.")
    return lean


def checked_source(omega, folder, data):
    if hashlib.sha256(data).hexdigest() != (folder / "input.sha256").read_text().strip():
        raise RuntimeError(f"Changed {folder.name} input")
    output = subprocess.check_output(
        [omega, "run", "build.omg"], input=data, cwd=folder,
        env=dict(os.environ, OMEGA_LIBRARY_ROOT=str(verify.COMPILER / "source/library")))
    if hashlib.sha256(output).hexdigest() != (folder / "output.sha256").read_text().strip():
        raise RuntimeError(f"Changed {folder.name} output")
    return output.decode()


def templates(omega, adapter):
    folder = HERE / "sphere"
    source = subprocess.check_output(["git", "show", f"{REVISIONS[ADAPTER]}:{REFERENCE}"], cwd=adapter)
    data = source + (HERE / "Reductions.lean").read_bytes()
    output = checked_source(omega, folder, data)
    standalone, inline = output.removesuffix("\n").split("\n-- compactness\n")
    return standalone, inline


def standalone(template, translated):
    goal = (HERE / "sphere/Goal.lean").read_text(encoding="utf-8")
    return change(template, "-- transported avoidance", translated) + "\n" + goal


def main():
    lean, _ = verify.lean_toolchain()
    omega = verify.prepare_compiler()
    translated = transport(omega)
    adapter = checkout(ADAPTER, REVISIONS[ADAPTER], fetch=True)
    template, _ = templates(omega, adapter)
    modules = {line[7:] for line in template.splitlines() if line.startswith("import ")}
    project, lake, env = verify.prepare_mathlib(lean, modules)
    script = standalone(template, translated)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp, "Sphere.lean")
        path.write_text(script, encoding="utf-8")
        result = verify.run([lake, "env", lean, "-j1", "-DwarningAsError=true", path], cwd=project, env=env)
    for line in ("'Transported.avoid' does not depend on any axioms",
                 "'Poincare.sphere' depends on axioms: [propext, Classical.choice, Quot.sound]",
                 "'Poincare.mathDB_of_compactness' depends on axioms: [propext, Classical.choice, Quot.sound]"):
        if line not in result.splitlines():
            raise RuntimeError(result)
    print(result.strip())


if __name__ == "__main__":
    main()
