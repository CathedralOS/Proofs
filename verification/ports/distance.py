"""Reference bindings and negative controls for distance."""
from ..model import NegativeControl, Port


def private_distance_ports():
    prefix = "_private.Mathlib.Data.Nat.Dist.0.Nat."
    zero = "|nat|::Nat::Zero"
    one = f"|nat|::Nat::Succ {{ prev: {zero} }}"
    def succ(x):
        return f"|nat|::Nat::Succ {{ prev: {x} }}"
    def add(x, y):
        return f"|nat|::add({x}, {y})"
    def sub(x, y):
        return f"|difference|::sub({x}, {y})"
    def expanded(x, y):
        return add(sub(x, y), sub(y, x))
    def identity(x, y):
        return f"|proof|::Identity::<|nat|::Nat>({x}, {y})"

    d = expanded("n", "m")
    for name, left, right, false_left, false_right, premise in [
        ("dist_add_add_left", expanded(add("k", "n"), add("k", "m")), d,
         expanded("n", add("k", "m")), d, None),
        ("dist_add_add_right", expanded(add("n", "k"), add("m", "k")), d,
         expanded(add("n", "k"), "m"), d, None),
        ("dist_eq_intro", expanded("n", "k"), expanded("l", "m"), expanded("n", "k"), expanded("n", "m"),
         identity(add("n", "m"), add("k", "l"))),
        ("dist_eq_sub_of_le", d, sub("m", "n"), d, sub("n", "m"), identity(sub("n", "m"), zero)),
        ("dist_eq_sub_of_le_right", d, sub("n", "m"), d, sub("m", "n"), identity(sub("m", "n"), zero)),
        ("dist_eq_zero", d, zero, d, one, identity("n", "m")),
        ("dist_succ_succ", expanded(succ("i"), succ("j")), expanded("i", "j"),
         expanded(succ("i"), "j"), expanded("i", "j"), None),
        ("dist_zero_left", expanded(zero, "n"), "n", expanded(zero, "n"), zero, None),
        ("dist_zero_right", expanded("n", zero), "n", expanded("n", zero), zero, None),
        ("dist_tri_left", sub("m", add(d, "n")), zero, sub("m", "n"), zero, None),
        ("dist_tri_right", sub("m", add("n", d)), zero, sub("m", "n"), zero, None),
        ("dist_tri_left'", sub("n", add(d, "m")), zero, sub("n", "m"), zero, None),
        ("dist_tri_right'", sub("n", add("m", d)), zero, sub("n", "m"), zero, None),
        ("eq_of_dist_eq_zero", "n", "m", "n", succ("m"), identity(d, zero)),
        ("dist.triangle_inequality", sub(expanded("n", "k"), add(d, expanded("m", "k"))), zero,
         sub(expanded("n", "k"), d), zero, None),
        ("dist_pos_of_ne", sub(one, expanded("i", "j")), zero, sub(one, expanded("i", "i")), zero,
         identity("|extrema|::equal_mark(i, j)", zero)),
    ]:
        wrapper = name.split(".")[-1].replace("'", "_prime")
        failure = f"cannot prove ensures contract for `arithmetic_{wrapper}`"
        goal = f"    {left},\n    {right})"
        controls = [NegativeControl(goal, f"    {false_left},\n    {false_right})",
                                    (failure, "no available equality proves the stated Identity"))]
        if premise:
            controls.append(NegativeControl(f"requires {premise}\n", "",
                                            (failure, "a cited law's premise is not established")))
        yield Port(prefix + name + "._proof_1_1", "MathlibNatDistancePrivate", f"PrivateDistance.{wrapper}", controls,
                   source_name="distance_private.omg", source_directory="arithmetic/natural/multiplication",
                   source_dependencies=("law.omg", "subtraction.omg", "add_cancel.omg", "distance.omg",
                                        "distance_bounds.omg", "distance_extrema.omg"),
                   mathlib_module="Mathlib.Data.Nat.Dist", axiom_dependencies=("propext", "Classical.choice", "Quot.sound"),
                   replay=False)


def natural_distance_scale_ports():
    classical = ("propext", "Classical.choice", "Quot.sound")
    zero = "|nat|::Nat::Zero"
    one = f"|nat|::Nat::Succ {{ prev: {zero} }}"
    def port(name, machine, wrapper, source, changes, axioms, extra_controls=()):
        diagnostic = (f"cannot prove ensures contract for `{machine}`", "no available equality proves the stated Identity")
        return Port(f"Nat.{name}", "MathlibNatDistanceScale", f"MathlibNatDistanceScale.{wrapper}",
                    [NegativeControl(old, new, diagnostic) for old, new in changes] + list(extra_controls),
                    source_name=source,
                    source_directory="arithmetic/natural/multiplication", source_dependencies=("law.omg", "subtraction.omg", "distance.omg"),
                    mathlib_module="Mathlib.Data.Nat.Dist", axiom_dependencies=axioms, replay=False)

    source = "distance_scale.omg"
    sub_nm, sub_mn = "|difference|::sub(n, m)", "|difference|::sub(m, n)"
    formula = f"|metric|::dist(n, m), |nat|::add({sub_nm}, {sub_mn})"
    yield port("dist.eq_1", "dist_eq_1", "distEquation", source, [
        (formula, f"|metric|::dist(n, m), {sub_nm}"), (formula, f"|metric|::dist(n, m), {sub_mn}"),
    ], ())

    for name, wrapper, left, right, result, citation in [
        ("dist_mul_right", "distMulRight", "n, k", "m, k", "|nat|::mul(|metric|::dist(n, m), k)",
         f"|nat|::add_mul({sub_nm}, {sub_mn}, k);"),
        ("dist_mul_left", "distMulLeft", "k, n", "k, m", "|nat|::mul(k, |metric|::dist(n, m))",
         "dist_mul_right(n, k, m);"),
    ]:
        args = f"|nat|::mul({left}), |nat|::mul({right})"
        original = f"|metric|::dist({args}), {result}"
        yield port(name, name, wrapper, source, [
            (original, f"|metric|::dist(n, |nat|::mul({right})), {result}"),
            (original, f"|metric|::dist(|nat|::mul({left}), m), {result}"),
            (original, f"|metric|::dist({args}), |metric|::dist(n, m)"), (citation, ""),
        ], classical)

    source = "distance_extrema.omg"
    sub = "|difference|::sub(maximum(i, j), minimum(i, j))"
    yield port("dist_eq_max_sub_min", "dist_eq_max_sub_min", "distEqMaxSubMin", source, [
        (sub, "|difference|::sub(minimum(i, j), maximum(i, j))"), (sub, "maximum(i, j)"),
        ("dist_eq_max_sub_min(a, b);", ""),
    ], ("propext",))

    premise = f"requires |proof|::Identity::<|nat|::Nat>(equal_mark(i, j), {zero})"
    two = f"|nat|::Nat::Succ {{ prev: {one} }}"
    adjacent_bound = f"|difference|::sub({one},\n    |metric|::dist({one}, {zero}))"
    stronger_bound = NegativeControl(adjacent_bound, adjacent_bound.replace(f"sub({one},", f"sub({two},"),
                                     ("cannot prove ensures contract for `adjacent_positive`",
                                      "no available equality proves the stated Identity"))
    yield port("dist_pos_of_ne", "dist_pos_of_ne", "distPosOfNe", source, [
        (premise, ""), (premise, "requires |proof|::Identity::<|nat|::Nat>(i, j)"),
        ("zero_distance_mark(i, j);", ""),
    ], classical, [stronger_bound])


def natural_distance_bound_ports():
    zero = "|nat|::Nat::Zero"
    dist = "|metric|::dist(n, m)"
    def bound(x, y):
        return f"ensures |proof|::Identity::<|nat|::Nat>(|difference|::sub({x}, {y}), {zero})"
    def port(name, wrapper, controls):
        return Port(f"Nat.{name}", "MathlibNatDistanceBounds", f"MathlibNatDistanceBounds.{wrapper}", controls,
                    source_name="distance_bounds.omg", source_directory="arithmetic/natural/multiplication",
                    source_dependencies=("law.omg", "subtraction.omg", "distance.omg", "add_cancel.omg"),
                    mathlib_module="Mathlib.Data.Nat.Dist", axiom_dependencies=("propext", "Classical.choice", "Quot.sound"),
                    replay=False)
    def refusal(name, old, new="", reason="no available equality proves the stated Identity"):
        machine = name.replace("'", "_prime").split(".")[-1]
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))

    for name, wrapper, value, endpoint, total, call in [
        ("dist_tri_right", "distTriRight", "m", "n", f"|nat|::add(n, {dist})", "dist_tri_right(a, b);"),
        ("dist_tri_right'", "distTriRightPrime", "n", "m", f"|nat|::add(m, {dist})", "dist_tri_right(m, n);"),
        ("dist_tri_left", "distTriLeft", "m", "n", f"|nat|::add({dist}, n)", "dist_tri_right(n, m);"),
        ("dist_tri_left'", "distTriLeftPrime", "n", "m", f"|nat|::add({dist}, m)", "dist_tri_right_prime(n, m);"),
    ]:
        original = bound(value, total)
        yield port(name, wrapper, [refusal(name, original, bound(value, endpoint)),
                                   refusal(name, original, bound(value, dist)), refusal(name, call)])

    name = "eq_of_dist_eq_zero"
    premise = f"requires |proof|::Identity::<|nat|::Nat>({dist}, {zero})\n"
    yield port(name, "eqOfDistEqZero", [
        refusal(name, "ensures |proof|::Identity::<|nat|::Nat>(n, m)",
                "ensures |proof|::Identity::<|nat|::Nat>(n, |nat|::Nat::Succ { prev: m })"),
        refusal(name, premise, reason="a cited law's premise is not established"),
        refusal(name, "    balance(n, m);\n", reason="a cited law's premise is not established"),
    ])

    name = "dist.triangle_inequality"
    outer, second = "|metric|::dist(n, k)", "|metric|::dist(m, k)"
    original = bound(outer, f"|nat|::add({dist}, {second})")
    yield port(name, "triangleInequality", [
        refusal(name, original, bound(outer, dist)), refusal(name, original, bound(outer, second)),
        refusal(name, "triangle_inequality(a, b, c);"),
        refusal(name, "dist_le_add(|nat|::Nat::Succ { prev: a }, k);"),
    ])


def natural_distance_ports():
    zero = "|nat|::Nat::Zero"
    nm = "|difference|::sub(n, m)"
    mn = "|difference|::sub(m, n)"
    proof = "|proof|::Identity::<|nat|::Nat>"
    classical = ("propext", "Classical.choice", "Quot.sound")
    for name, wrapper, lhs, rhs, premise, citations, axioms in [
        ("dist_comm", "distComm", "dist(n, m)", "dist(m, n)", None,
         [f"|nat|::add_comm({nm}, {mn});"], ("propext",)),
        ("dist_self", "distSelf", "dist(n, n)", zero, None,
         ["|difference|::sub_self(n);"], ("propext",)),
        ("dist_eq_zero", "distEqZero", "dist(n, m)", zero, "n, m", ["dist_self(n);"], classical),
        ("dist_eq_sub_of_le", "distEqSubOfLe", "dist(n, m)", mn, f"{nm}, {zero}",
         [f"|nat|::zero_add({mn});"], classical),
        ("dist_eq_sub_of_le_right", "distEqSubOfLeRight", "dist(n, m)", nm, f"{mn}, {zero}", [], classical),
        ("dist_zero_right", "distZeroRight", f"dist(n, {zero})", "n", None, ["|difference|::zero_sub(n);"], classical),
        ("dist_zero_left", "distZeroLeft", f"dist({zero}, n)", "n", None,
         [f"dist_comm({zero}, n);", "dist_zero_right(n);"], classical),
        ("dist_add_add_right", "distAddAddRight", "dist(|nat|::add(n, k), |nat|::add(m, k))", "dist(n, m)", None,
         ["sub_add_right(n, m, k);", "sub_add_right(m, n, k);"], classical),
        ("dist_add_add_left", "distAddAddLeft", "dist(|nat|::add(k, n), |nat|::add(k, m))", "dist(n, m)", None,
         ["|nat|::add_comm(k, n);", "|nat|::add_comm(k, m);", "dist_add_add_right(n, k, m);"], classical),
        ("dist_eq_intro", "distEqIntro", "dist(n, k)", "dist(l, m)", "|nat|::add(n, m), |nat|::add(k, l)",
         ["dist_add_add_right(n, m, k);", "dist_add_add_left(k, l, m);"], classical),
        ("dist_succ_succ", "distSuccSucc", "dist(|nat|::Nat::Succ { prev: i }, |nat|::Nat::Succ { prev: j })",
         "dist(i, j)", None, ["|difference|::succ_sub_succ(i, j);", "|difference|::succ_sub_succ(j, i);"], classical),
    ]:
        diagnostic = (f"cannot prove ensures contract for `{name}`", "no available equality proves the stated Identity")
        start = f"ensures {proof}({lhs}, "
        goal = start + rhs + ")"
        controls = [NegativeControl(goal, start + f"|nat|::Nat::Succ {{ prev: {rhs} }})", diagnostic)]
        if premise:
            controls.append(NegativeControl(f"requires {proof}({premise})\n", "", diagnostic))
        controls.extend(NegativeControl(f"    {call}\n", "", diagnostic) for call in citations)
        yield Port(f"Nat.{name}", "MathlibNatDistance", f"MathlibNatDistance.{wrapper}", controls,
                   source_name="distance.omg", source_directory="arithmetic/natural/multiplication",
                   source_dependencies=("law.omg", "subtraction.omg"), mathlib_module="Mathlib.Data.Nat.Dist",
                   axiom_dependencies=axioms, replay=False)


PORTS = (
    *natural_distance_ports(),
    *natural_distance_bound_ports(),
    *natural_distance_scale_ports(),
    *private_distance_ports(),
)
