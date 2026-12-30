"""Require a compiler to check the actual proof terms and refuse damaged variants."""
import argparse
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile

from mathematical_definition import ROOT

# The declaration must fail in the mathematical kernel. Import errors,
# unimplemented language features, and unrelated diagnostics are failures.
TERMS = {
    "mathematics/arithmetic/divisibility/remainder.omg": {
        "common_divides_remainder": ("multiply(m, a, right)", "multiply(m, a, left)"),
    },
    "mathematics/logic/diagonal/cantor.omg": {
        "refute": ("forward(p, p)", "p"),
        "diagonal": ("backward(refute::<v>(rows(a, a), F, forward))", "forward"),
        "missing": ("forward(a), backward(a)", "backward(a), forward(a)"),
    },
    "landmarks/riemann/from_strip.omg": {
        "exclude": ("classify(on_boundary)", "on_boundary"),
        "from_strip": ("specialize(s, zero));", "zero);"),
        "right_of_half": ("boundary(c, s, away, zero)", "positive(s, above)"),
        "primitive_strip": ("lower, upper, zero", "upper, lower, zero"),
    },
    "landmarks/riemann/reflection/primitive.omg": {
        "reflect_zero": ("direct(descend(zero))", "direct(zero)"),
    },
    "landmarks/riemann/estimate/estimate.omg": {
        "interpolate": ("scale(floor_power, mul(two, power), rounding)", "rounding"),
    },
    "landmarks/riemann/estimate/floor.omg": {
        "floor_loss": ("upper, positive), unit(cap)", "lower, positive), unit(cap)"),
    },
    "landmarks/riemann/estimate/integer.omg": {
        "weighted_sum": ("left(correction, U, weight, third, positive)", "third"),
    },
    "landmarks/riemann/reflection/factors/product.omg": {
        "separate": ("move(b, a, equality, bounded)", "bounded"),
        "cancel": ("right_unit(a)", "left_unit(a)"),
        "impossible": ("grows, bottom)", "grows, bounded)"),
        "factor": ("sub(one, mul(coeff(i), inv(power(i))));", "i;"),
        "at_index": ("growth(i, chosen)", "bound(i, chosen)"),
        "product_nonzero": ("nz, closed, unit_nz,", "nz, closed, bottom,"),
    },
    "landmarks/riemann/tauberian/clipped.omg": {
        "clipped_shift": ("difference(a, b, ordered)", "difference(b, a, ordered)"),
    },
    "landmarks/poincare/sums/radial_unique.omg": {
        "match_radius": ("change(r, s, y, radius)", "change(s, r, y, radius)"),
        "radial_unique": ("measure(scale(r, x), scale(s, y), point)", "measure(scale(s, y), scale(r, x), point)"),
    },
    "landmarks/poincare/action_descends.omg": {
        "quotient_one": ("map(g, h)", "map(h, g)"),
        "action_descends": ("fixed(quotient(g, h), act(h, x)", "fixed(quotient(h, g), act(h, x)"),
    },
    "landmarks/riemann/criterion/characters/twist.omg": {
        "negative_value": ("positive, negative)", "negative, positive)"),
        "exclude_fixed": ("fixed, value)", "value, fixed)"),
        "contrast": ("swap(a, m, b)", "swap(a, b, m)"),
        "weight": ("mul(a(i), m);", "i;"),
        "difference": ("sub(mul(a(i), m), mul(t(i), m));", "i;"),
        "term": ("point(b, m, a(i)", "point(m, b, a(i)"),
        "weighted_contrast": ("a, t, b, m, twist)", "t, a, b, m, twist)"),
    },
    "landmarks/riemann/construction/record/principal.omg": {
        "principal": ("law(i, k)", "law(k, i)"),
    },
    "landmarks/riemann/construction/windows.omg": {
        "advance": ("successor(d, i)", "successor(i, d)"),
        "separate_windows": ("increasing(add(i, one), j, apart)", "increasing(i, j, apart)"),
    },
    "landmarks/riemann/inequality/spread/contract.omg": {
        "contract": ("tangent, active)", "tangent, positive)"),
    },
    "landmarks/riemann/inequality/cancel.omg": {
        "cancel_average": ("divide(r, limit, n, count,", "divide(r, limit, n, dim,"),
    },
    "landmarks/riemann/criterion/zeros/residue.omg": {
        "restore": ("b, vanish), absorb(b)", "b, valid), absorb(b)"),
        "count_zero": ("positive, regular), residue", "regular, positive), residue"),
        "order_zero": ("bound, vanish), lower(order)", "bound, vanish), lower(total)"),
        "detect": ("sum(order), bound(i)", "order(i), bound(i)"),
    },
    "landmarks/poincare/transport/rank_one.omg": {
        "rank_one": ("observe(D(x), D(y), point)", "observe(D(y), D(x), point)"),
    },
    "landmarks/poincare/atlas/seam_sign.omg": {
        "frame_scale": ("reciprocal(r, radius)),", "reciprocal(gap, radius)),"),
        "seam_sign": ("cancel(det, source, forward,", "cancel(det, target, forward,"),
    },
    "landmarks/riemann/criterion/criterion.omg": {
        "change_exponent": ("transport(bound(d), estimate(d, congruent))", "estimate(d, congruent)"),
        "exclude_zero": ("lift(off_pole(below), zero)", "zero"),
    },
    "landmarks/poincare/avoid.omg": {
        "avoid": ("same(piece(index), inside)", "inside"),
    },
    "landmarks/poincare/retract_unique.omg": {
        "precompose": ("test(f(a))", "test(a)"),
        "retract_unique": ("lift(x, test, initial)", "initial"),
    },
    "landmarks/poincare/inverse_bound.omg": {
        "distance_lt_double": ("triangle(x, y, z), add_lt", "short, add_lt"),
        "inverse_bound": ("clearance, d(x, z), moved, outside", "clearance, d(x, z), moved, moved"),
    },
    "landmarks/poincare/composition.omg": {
        "pullback": ("test(f(x));", "test(x);"),
        "compose_left": ("inner(f(x), pullback::<B, A, Y>(p, test), initial)", "initial"),
        "compose_right": ("(q, g, p, f, holds, outer, inner,", "(q, g, p, f, holds, inner, outer,"),
        "continuous_comp": ("cg(t, opened)", "opened"),
    },
}


def variants(original, changes):
    declarations = re.findall(r"^(?:public )?let (\w+)", original, re.MULTILINE)
    if declarations != list(changes):
        raise ValueError(f"Expected one control per definition in order, found {declarations}")
    yield None, original
    for name, (step, substitution) in changes.items():
        if original.count(step) != 1 or step == substitution:
            raise ValueError(f"Expected a unique mutation site for {name}")
        yield name, original.replace(step, substitution)


def check(compiler, library, path, changes):
    original = (ROOT / path).read_text()
    if (library / "core/proof/foundation.omg").exists():
        original = original.replace("/core/foundation.omg", "/core/proof/foundation.omg")
    good = True
    for name, variant in variants(original, changes):
        with tempfile.TemporaryDirectory() as directory:
            Path(directory, "proof.omg").write_text(variant)
            process = subprocess.run(
                [compiler, "--check", "proof.omg"], cwd=directory, stdin=subprocess.DEVNULL,
                timeout=120, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                env=dict(os.environ, OMEGA_LIBRARY_ROOT=str(library)))
        if name is None:
            passed = process.returncode == 0 and "compiled " in process.stdout
            kind = "original"
        else:
            passed = (process.returncode == 1 and f"declaration `{name}`" in process.stdout
                      and "TypeMismatch" in process.stdout)
            kind = f"mutation of {name}"
        print("PASS" if passed else "FAIL", path, kind, flush=True)
        if not passed:
            print(process.stdout.strip(), flush=True)
        good &= passed
    return good


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("--binary", type=Path, help="Override the checkout's default release executable")
    args = parser.parse_args()
    checkout = args.checkout.resolve()
    compiler = (args.binary or checkout / "target/release/omega").resolve()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True)
    print(revision.strip(), compiler)
    results = [check(compiler, checkout / "source/library", *term) for term in TERMS.items()]
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main())
