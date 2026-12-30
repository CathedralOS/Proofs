"""Check connected sum transport, cap filling and the sphere laws on the canonical atlas."""
import argparse

from geometry import ENDPOINTS, HERE, MATHLIB, PREFIX, atlas, presentation, rank_one, rank_source, sources
from atlas import check as canonical
from compactness import OUT, verify

WORK = OUT.parent / "transport"
FLAGS = ("-j1", "-DwarningAsError=true")
RANK = ("injective_rank_one", "injective_radial", "zero_tangent", "zero_radial")
PRINT_RANK = "\n#print axioms Transported.rank_one\n" + "".join(
    f"#print axioms Poincare.Transport.{name}\n" for name in RANK)


def reports(result, *, full=False, rank_only=False):
    lines = result.splitlines()
    if "'Transported.rank_one' does not depend on any axioms" not in lines:
        raise RuntimeError(result)
    local = RANK if rank_only else RANK + ("transport", "unit", "smooth")
    names = [f"Poincare.Transport.{n}" for n in local]
    if full:
        names.extend(("Poincare.from_factors", "Poincare.standard_factor", "Poincare.reconstruct",
                      "Poincare.from_presentation"))
    for name in names:
        if f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in lines:
            raise RuntimeError(f"Unexpected Lean report for {name}: {result}")
    if rank_only:
        print(result.strip())
    else:
        canonical.reports(result, full)


def combine(previous, full):
    imports = "".join(f"import {name}\n" for name in ENDPOINTS)
    body = (HERE / "SphereLaws.lean").read_text()
    if not full:
        body = body.partition("-- FULL RECONSTRUCTION")[0]
    else:
        body += "\n" + (HERE / "Presentation.lean").read_text()
    return imports + canonical.combine(previous, full) + PRINT_RANK + body


def build(lean, release, roots, extra, previous, sign, rank, full, *, work=atlas.WORK):
    additions = sources(release, rank)
    endpoints = ENDPOINTS
    if full:
        previous = presentation(release, previous, additions)
        endpoints += (PREFIX + "Presentation",)
    project, env = atlas.atlas(lean, release, sign, roots, extra,
                               work=work, additions=additions, endpoints=endpoints)
    return project, env, combine(previous, full), additions


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--rank-only", action="store_true", help="check the radial derivative in isolation")
    mode.add_argument("--full", action="store_true", help="include smoothing and the MathDB target")
    args = parser.parse_args()
    WORK.mkdir(parents=True, exist_ok=True)
    if args.rank_only:
        lean, _ = verify.lean_toolchain()
        term = rank_one(verify.prepare_compiler())
        project, lake, env = verify.prepare_mathlib(lean, (MATHLIB,))
        script = WORK / "RankOne.lean"
        script.write_text(rank_source(term) + PRINT_RANK, encoding="utf-8")
        result = verify.run([lake, "env", lean, *FLAGS, script], cwd=project, env=env)
        reports(result, rank_only=True)
        return
    lean, release, omega, roots, extra, previous, sign = canonical.inputs(args.full)
    project, env, source, _ = build(lean, release, roots, extra, previous, sign, rank_one(omega), args.full)
    script = WORK / ("TransportTarget.lean" if args.full else "Transport.lean")
    script.write_text(source, encoding="utf-8")
    result = verify.run([lean, *FLAGS, script], cwd=project, env=env)
    reports(result, full=args.full)


if __name__ == "__main__":
    main()
