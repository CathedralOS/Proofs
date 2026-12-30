"""Check the map laws, their Lean interpretation and the conditional reductions."""
import os
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import verify


def change(source, old, new):
    if source.count(old) != 1:
        raise RuntimeError(f"Expected exactly one mutation site for {old!r}")
    return source.replace(old, new)


def check_omega():
    compiler = verify.prepare_compiler()
    env = dict(os.environ, OMEGA_LIBRARY_ROOT=str(verify.COMPILER / "source/library"))

    def check(source, expected):
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "composition.omg").write_text(source, encoding="utf-8")
            return verify.run(["mbx", "exec", compiler, "--check", "composition.omg"],
                              cwd=tmp, env=env, expected=(expected,))

    source = (HERE / "composition.omg").read_text(encoding="utf-8")
    result = check(source, 0)
    if "compiled " not in result:
        raise RuntimeError(result)
    changed_point = change(source, "x: A, test: A", "x: A, y: A, test: A")
    for name, mutation in (
        ("compose_left", change(changed_point, "): holds(test(x))", "): holds(test(y))")),
        ("compose_right", change(source, "holds, outer, inner", "holds, inner, outer")),
        ("continuous_comp", change(source, "cg(t, opened)", "opened")),
    ):
        result = check(mutation, 1)
        if f"mathematical declaration `{name}`" not in result or "TypeMismatch" not in result:
            raise RuntimeError(result)
        print(f"Omega checked {name} and rejected its mutation.")


def check_lean():
    lean, _ = verify.lean_toolchain()
    modules = {"Mathlib.Geometry.Manifold.Diffeomorph", "Mathlib.Geometry.Manifold.Instances.Sphere",
               "Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected"}
    checkout, lake, env = verify.prepare_mathlib(lean, modules)

    def check(path, expected=0):
        return verify.run([lake, "env", lean, "-DwarningAsError=true", path],
                          cwd=checkout, env=env, expected=(expected,))

    composition = HERE / "Composition.lean"
    classical = "depends on axioms: [propext, Classical.choice, Quot.sound]"
    no_axioms = "does not depend on any axioms"
    for path, expected in (
        (composition, {"compose_left": no_axioms, "compose_right": no_axioms,
                       "continuous_comp": no_axioms, "assemble": "depends on axioms: [Quot.sound]",
                       "finish": classical}),
        (HERE / "Reductions.lean", {"topological_of_smooth": classical,
                                  "mathDB_of_topological": classical}),
    ):
        result = check(path)
        for name, report in expected.items():
            if f"'Poincare.{name}' {report}" not in result.splitlines():
                raise RuntimeError(f"Unexpected Lean report for {name}: {result}")
        print(result.strip())

    # Keep the endpoint type and substitute an arbitrary homeomorphism.
    source = change(composition.read_text(encoding="utf-8"), "theorem finish (f :",
                    "theorem finish (other : A ≃ₜ C) (f :")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp, "Other.lean")
        path.write_text(change(source, "(f.trans lift.symm).toHomeomorph := rfl", "other := rfl"),
                        encoding="utf-8")
        failure = check(path, 1)
        if ("error: Type mismatch" not in failure
                or "assemble f.toHomeomorph lift.toHomeomorph.symm = other" not in failure):
            raise RuntimeError(failure)
    print("Lean rejected substitution of a different homeomorphism.")


if __name__ == "__main__":
    check_omega()
    check_lean()
