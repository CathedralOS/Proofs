"""Use the transported Omega avoidance lemma inside the Lean proof for S³."""
import os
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


def specialize(source, translated):
    # Resolve one renamed mathlib API without disabling deprecation checks.
    source = change(source, "Submodule.closed_of_finiteDimensional",
                    "Submodule.isClosed_of_finiteDimensional")
    source = change(source, "namespace DifferentialGeometry.Topology",
                    translated + "\nnamespace DifferentialGeometry.Topology")
    # Keep the upstream loop subdivision and contraction. Replace only the
    # inference that the subdivided loop misses the chosen sphere point.
    return change(source, """      rw [Set.mem_singleton_iff] at hs
      rw [hs] at hmem
      exact hq i hi hmem""", """      exact Transported.avoid _ _ (Fin n) (fun t => δ t)
        (fun j y => (y : EuclideanSpace ℝ (Fin (k + 1))) ∈ Submodule.span ℝ {p j, p (j.val + 1)})
        q False (fun j => hq j j.isLt) s ⟨i, hi⟩ hmem
        (fun pred e => Set.mem_singleton_iff.mp hs ▸ e)""")


def main():
    lean, _ = verify.lean_toolchain()
    translated = transport(verify.prepare_compiler())
    upstream = checkout(ADAPTER, REVISIONS[ADAPTER], fetch=True)
    source = verify.run(["git", "show", f"{REVISIONS[ADAPTER]}:{REFERENCE}"], cwd=upstream)
    modules = {line[7:] for line in source.splitlines() if line.startswith("import ")}
    project, lake, env = verify.prepare_mathlib(lean, modules)
    reductions = (HERE / "Reductions.lean").read_text(encoding="utf-8")
    reductions = "\n".join(line for line in reductions.splitlines() if not line.startswith("import ")
                           or line[7:] not in modules)
    script = specialize(source, translated) + "\n" + reductions + """
namespace Poincare
open scoped ContinuousMap

theorem sphere : SimplyConnectedSpace Sphere :=
  DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_two_le (k := 3) (by decide)

theorem mathDB_of_compactness (topological : Topological.{0})
    (compact : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace Model M],
      M ≃ₕ Sphere → CompactSpace M) : MathDB :=
  mathDB_of_topological topological compact sphere

#print axioms Transported.avoid
#print axioms sphere
#print axioms mathDB_of_compactness
end Poincare
"""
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
