"""Reference bindings and negative controls for integers."""
from ..model import NegativeControl, Port


def integer_associated_port():
    def equal(a, b):
        return f"|proof|::Identity::<|nat|::Nat>({a}, {b})"
    def changed(machine, old, new, reason="no available equality proves"):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))

    forward, reverse = "associate_of_equal_magnitudes", "equal_magnitudes_of_associate"
    magnitudes = equal("a", "b")
    controls = [changed(forward, f"requires {magnitudes}\n", "")]
    parts = [equal(f"{part}(act(u, s), a)", f"{part}(t, b)") for part in ("positive", "negative")]
    for part in ("positive", "negative"):
        witness = equal(f"{part}(act(unit_between(s, t), s), a)", f"{part}(t, b)")
        controls.append(changed(forward, witness, witness.replace("unit_between(s, t)", "|nat|::Nat::Zero")))
    requires = "requires " + ",\n        ".join(parts)
    for part in parts:
        controls.append(changed(reverse, requires, "requires " + part, "a cited law's premise is not established"))
    controls.append(changed(reverse, "ensures " + magnitudes + "\n{\n    magnitude_from_parts",
                            "ensures " + equal("a", "|nat|::Nat::Succ { prev: b }") + "\n{\n    magnitude_from_parts"))
    return Port("Int.natAbs_eq_iff_associated", "MathlibIntAssociated", "IntAssociated.magnitudeIff", controls,
                source_directory="arithmetic/natural/multiplication", source_name="integer_associated.omg",
                source_dependencies=("law.omg",), mathlib_module="Mathlib.Data.Int.Associated",
                axiom_dependencies=("propext", "Classical.choice"), replay=False)


def natural_square_root_ports():
    module = "Mathlib.Data.Nat.Sqrt"
    one, zero = "|sqrt|::one()", "|nat|::Nat::Zero"
    def succ(x):
        return f"|sqrt|::next({x})"
    def root(x):
        return f"|sqrt|::root({x})"
    def add(a, b):
        return f"|nat|::add({a}, {b})"
    def square(x):
        return f"|nat|::mul({x}, {x})"
    def power(x):
        return f"|nat|::pow({x}, {succ(one)})"
    def eq(x, y):
        return f"|proof|::Identity::<|nat|::Nat>({x}, {y})"
    def result(machine, x, y, following=""):
        original = "ensures " + eq(x, y) + following
        replacement = "ensures " + eq(x, succ(y)) + following
        return NegativeControl(original, replacement, (f"cannot prove ensures contract for `{machine}`",
                                                       "no available equality proves"))
    def missing(machine, before, after):
        return NegativeControl(before, after, (f"cannot prove ensures contract for `{machine}`", "a cited law's premise"))
    fi = "|order|::floor_input(k, r)"
    fn = root(fi)
    one_step = f"|sqrt|::choose(|sqrt|::gap(n), {zero}, {one})"
    controls = {
        "root_zero": result("root_zero", root(zero), zero),
        "root_one": result("root_one", root(one), one),
        "root_two": result("root_two", root(succ(one)), one),
        "monotone": result("monotone", root(add("n", "d")), add(root("n"), "|order|::root_gain(n, d)")),
        "successor_bound": result("successor_bound", succ(root("n")), add(root(succ("n")), one_step)),
        "below_three": result("below_three", succ(succ(one)), add(fi, "g")),
        "root_of_zero": result("root_of_zero", root("n"), zero),
        "root_one_lt_two": result("root_one_lt_two", succ(root("n")), succ(one)),
        "self_factor": result("self_factor", square("n"), add("n", succ("d"))),
        "initial_square": result("initial_square", add(square("k"), "r"), add(square("k"), "r")),
    }
    room = eq("|sqrt|::twice(k)", add("g", "r"))
    for kind, family, operation in [("product", "square", square), ("power", "power", power)]:
        at, after = "at_" + kind, "after_" + kind
        controls[at] = result(at, root(operation("k")), "k")
        floor_claim = eq(root(add(operation("k"), "r")), "k")
        controls[after] = NegativeControl(f"requires {room}\nensures {floor_claim}", "ensures " + floor_claim,
                                          (f"cannot prove ensures contract for `{after}`", "a cited law's premise"))
        for name, conclusion in [("lower_" + family, eq(fi, add(operation(fn), "r"))),
                                 ("upper_" + family, eq(operation(succ(fn)), add(succ(fi), "g")))]:
            claim = "ensures " + conclusion
            controls[name] = missing(name, f"requires {room}\n" + claim, claim)
        witness, use = family + "_witness", family + "_of_witness"
        observed = f"|sqrt|::square_value({zero}, {root('n')})" if family == "square" else power(root("n"))
        controls[witness] = result(witness, observed, "n", "\n{}")
        premise = eq(operation("k"), "n")
        claim = "ensures " + eq(operation(root("n")), "n")
        controls[use] = missing(use, f"requires {premise}\n" + claim, claim)
        forward, reverse = "bound_" + kind, kind + "_bound"
        controls[forward] = result(forward, fi, add(operation("a"), add("|order|::square_gain(a, d)", "r")))
        premise = eq("n", add(operation("a"), "d"))
        conclusion = eq(root("n"), add("a", f"|order|::root_gain({square('a')}, d)"))
        controls[reverse] = NegativeControl(f"requires {premise}\nensures {conclusion}", "ensures " + conclusion,
                                            (f"cannot prove ensures contract for `{reverse}`", "a cited law's premise"))

    # Removing a defining interval bound produces an input from the next square.
    # Removing the zero-root condition admits any nonzero square.
    claim = "ensures " + eq(fi, zero) + "\n{\n    |order|::floor_root"
    before = "requires " + room + ",\n        " + eq(fn, zero) + "\n" + claim
    controls["at_zero_interval"] = missing("at_zero_interval", before, "requires " + room + "\n" + claim)
    claim = "ensures " + eq(square(succ("k")), add(succ(add(square("k"), "r")), "g"))
    controls["normalize_upper_gap"] = missing("normalize_upper_gap", f"requires {room}\n" + claim, claim)

    gap_controls = {}
    for name, x, y in [("root_below_input", succ("n"), add(root(succ(succ("n"))), "deficit(n)")),
                       ("root_at_most_input", "n", add(root("n"), "root_allowance(n)")),
                       ("logarithm_lower", f"|nat|::pow({succ(one)}, {one})", succ(one)),
                       ("logarithm_upper", f"|nat|::pow({succ(one)}, {succ(one)})", add(succ(succ(one)), one))]:
        gap_controls[name] = [result(name, x, y)]
    for machine, first, second in [("left_factor", "k", add("k", "d")), ("right_factor", add("k", "d"), "k")]:
        premise = eq("n", f"|nat|::mul({first}, {second})")
        gap_controls[machine] = [missing(machine, "requires " + premise + "\n", "")]
    for machine, left, right in [
        ("no_integer_between", eq("t", add("m", succ("d"))), eq(succ("m"), add("t", succ("e")))),
        ("no_square_between", eq("|sqrt|::twice(m)", add("g", succ("q"))), eq(square("t"), add(square("m"), succ("q")))),
        ("no_power_between", eq("|sqrt|::twice(m)", add("g", succ("q"))), eq(power("t"), add(power("m"), succ("q")))),
    ]:
        before = f"requires {left},\n        {right}\n"
        gap_controls[machine] = [missing(machine, before, f"requires {keep}\n") for keep in (left, right)]
    for name in ["floor_upper_sum", "next_square_bound"]:
        header = f"public machine {name}(k: |nat|::Nat, r: |nat|::Nat, g: |nat|::Nat)\n"
        gap_controls[name] = [missing(name, header + "requires " + room + "\n", header)]

    order_controls = {}
    for machine, before, after in [
        ("exclude_opposite", "le, a, b, F, opposite));", "le, b, a, F, opposite));"),
        ("strict_of_exclusion", "retain_back::<u, v, A>(le, a, b)), no);", "retain_back::<u, v, A>(le, b, a)), no);"),
    ]:
        order_controls[machine] = NegativeControl(before, after, (f"mathematical declaration `{machine}`",
                                                                 "ArgumentTypeMismatch"))

    def port(suffix, wrapper, methods):
        name = "Nat." + suffix
        if "." in suffix:
            name = f"_private.{module}.0.{name}"
        machines = methods.split()
        directory = "arithmetic/natural/multiplication"
        source = "natural_square_roots.omg"
        dependencies = ("law.omg", "subtraction.omg", "integer_sqrt.omg", "square_order.omg")
        if machines[0] in gap_controls:
            selected = [c for m in machines for c in gap_controls[m]]
            source = "natural_square_gaps.omg"
            dependencies += ("natural_square_roots.omg",)
        elif machines[0] in order_controls:
            selected = [order_controls[m] for m in machines]
            directory, source, dependencies = "order/complement", "law.omg", ()
        else:
            selected = [controls[m] for m in machines]
        axioms = ("propext", "Classical.choice", "Quot.sound")
        if suffix == "log2_two":
            axioms = ("propext", "Quot.sound")
        elif machines[0] in order_controls:
            axioms = ("propext",)
        return Port(name, "MathlibNaturalSqrt", "NaturalSqrt." + wrapper, selected, source_directory=directory,
                    source_name=source, source_dependencies=dependencies, mathlib_module=module,
                    axiom_dependencies=axioms, replay=False)

    yield port("sqrt_zero", "sqrt_zero", "root_zero")
    yield port("sqrt_one", "sqrt_one", "root_one")
    yield port("sqrt_two", "sqrt_two", "root_two")
    yield port("sqrt_le_sqrt", "sqrt_le_sqrt", "monotone")
    yield port("sqrt_succ_le_succ_sqrt", "sqrt_succ_le_succ_sqrt", "successor_bound")
    yield port("le_three_of_sqrt_eq_one", "le_three_of_sqrt_eq_one", "below_three")
    yield port("sqrt_eq_zero", "sqrt_eq_zero", "at_zero_interval root_of_zero")
    yield port("sqrt_pos", "sqrt_pos", "at_zero_interval root_of_zero")
    yield port("sqrt_one._simp_1_1", "sqrt_one_simp1_1", "lower_square upper_square after_product")
    yield port("sqrt_zero._simp_1_1", "sqrt_zero_simp1_1", "lower_square upper_square after_product")
    yield port("sqrt_two._simp_1_1", "sqrt_two_simp1_1", "lower_square upper_square after_product")
    yield port("sqrt_add_eq._proof_1_1", "sqrt_add_eq_proof1_1", "normalize_upper_gap")
    yield port("sqrt_add_eq._proof_1_2", "sqrt_add_eq_proof1_2", "initial_square")
    yield port("sqrt_eq_zero._proof_1_1", "sqrt_eq_zero_proof1_1", "at_zero_interval")
    yield port("sqrt_eq_zero._proof_1_2", "sqrt_eq_zero_proof1_2", "root_of_zero")
    yield port("le_three_of_sqrt_eq_one._proof_1_1", "le_three_of_sqrt_eq_one_proof1_1", "root_one_lt_two")
    yield port("sqrt_lt_self._proof_1_1", "sqrt_lt_self_proof1_1", "self_factor")
    yield port("lt_succ_sqrt'", "lt_succ_sqrtPow", "upper_power")
    yield port("sqrt_le'", "sqrt_lePow", "lower_power")
    yield port("sqrt_eq", "sqrt_eq", "at_product")
    yield port("sqrt_add_eq", "sqrt_add_eq", "after_product")
    yield port("eq_sqrt", "eq_sqrt", "lower_square upper_square after_product")
    yield port("exists_mul_self", "exists_mul_self", "square_of_witness square_witness")
    yield port("le_sqrt", "le_sqrt", "bound_product product_bound")
    yield port("sqrt_lt", "sqrt_lt", "bound_product product_bound")
    yield port("sqrt_mul_sqrt_lt_succ", "sqrt_mul_sqrt_lt_succ", "lower_square")
    yield port("succ_le_succ_sqrt", "succ_le_succ_sqrt", "upper_square")
    yield port("sqrt_lt._simp_1_2", "sqrt_lt_simp1_2", "bound_product product_bound")
    yield port("sqrt_eq'", "sqrt_eqPow", "at_power")
    yield port("sqrt_add_eq'", "sqrt_add_eqPow", "after_power")
    yield port("eq_sqrt'", "eq_sqrtPow", "lower_power upper_power after_power")
    yield port("exists_mul_self'", "exists_mul_selfPow", "power_of_witness power_witness")
    yield port("le_sqrt'", "le_sqrtPow", "bound_power power_bound")
    yield port("sqrt_lt'", "sqrt_ltPow", "bound_power power_bound")
    yield port("sqrt_mul_sqrt_lt_succ'", "sqrt_mul_sqrt_lt_succPow", "lower_power")
    yield port("succ_le_succ_sqrt'", "succ_le_succ_sqrtPow", "upper_power")
    yield port("sqrt_lt'._simp_1_2", "sqrt_ltPow_simp1_2", "bound_power power_bound")
    yield port("add_one_sqrt_le_of_ne_zero", "add_one_sqrt_le_of_ne_zero", "root_below_input")
    yield port("sqrt_lt_self", "sqrt_lt_self", "root_below_input")
    yield port("sqrt_le_self", "sqrt_le_self", "root_at_most_input")
    yield port("sqrt_le_add", "sqrt_le_add", "floor_upper_sum")
    yield port("le_sqrt_of_eq_mul", "le_sqrt_of_eq_mul", "left_factor right_factor")
    yield port("log2_two", "log2_two", "logarithm_lower logarithm_upper")
    yield port("not_exists_sq", "not_exists_sq", "no_square_between")
    yield port("not_exists_sq'", "not_exists_sqPow", "no_power_between")
    yield port("not_exists_sq._proof_1_1", "not_exists_sq_proof1_1", "no_integer_between")
    yield port("sqrt_succ_le_succ_sqrt._proof_1_1", "sqrt_succ_le_succ_sqrt_proof1_1", "next_square_bound")
    yield port("sqrt_lt._simp_1_1", "sqrt_lt_simp1_1", "exclude_opposite strict_of_exclusion")
    yield port("sqrt_lt'._simp_1_1", "sqrt_ltPow_simp1_1", "exclude_opposite strict_of_exclusion")


def partial_subtraction_ports():
    module = "Mathlib.Data.Nat.PSub"
    zero, ty = "|nat|::Nat::Zero", "|nat|::Nat"
    def succ(n):
        return f"|nat|::Nat::Succ {{ prev: {n} }}"
    def eq(a, b):
        return f"|proof|::Identity::<{ty}>({a}, {b})"
    def result(machine, a, b, wrong):
        return NegativeControl("ensures " + eq(a, b), "ensures " + eq(a, wrong),
                               (f"cannot prove ensures contract for `{machine}`", "no available equality proves"))
    def missing(machine, a, b, reason="a cited law's premise"):
        return NegativeControl("requires " + eq(a, b) + "\n", "", (f"cannot prove ensures contract for `{machine}`", reason))
    advanced, past = "|nat|::add(k, n)", f"|nat|::add({succ('m')}, k)"
    present, absent = f"psub({advanced}, n)", f"psub(m, {past})"
    none, some_zero = "none()", f"some({zero})"
    checks = {
        "pred_zero": result("pred_zero", f"ppred({zero})", none, some_zero),
        "pred_succ": result("pred_succ", f"ppred({succ('n')})", "some(n)", none),
        "sub_zero": result("sub_zero", f"psub(m, {zero})", "some(m)", none),
        "sub_succ": result("sub_succ", f"psub(m, {succ('n')})", "bind_pred(psub(m, n))", "psub(m, n)"),
        "pred_default": result("pred_default", "|difference|::pred(n)", "get_or_zero(ppred(n))", "ppred(n)"),
        "sub_default": result("sub_default", "|difference|::sub(m, n)", "get_or_zero(psub(m, n))", "psub(m, n)"),
        "sub_add": result("sub_add", "psub(m, |nat|::add(n, k))", "bind_sub(psub(m, n), k)", "psub(m, n)"),
        "pred_is_none": missing("pred_is_none", "ppred(n)", none, "no available equality proves"),
        "none_is_pred": missing("none_is_pred", "n", zero, "no available equality proves"),
        "pred_is_some": missing("pred_is_some", "ppred(n)", "some(m)", "no available equality proves"),
        "some_is_pred": missing("some_is_pred", succ("m"), "n", "no available equality proves"),
        "pred_of_positive": result("pred_of_positive", f"ppred({succ('k')})", f"some(|difference|::pred({succ('k')}))", none),
        "in_range": result("in_range", present, "some(k)", none),
        "out_of_range": result("out_of_range", absent, none, some_zero),
        "sub_of_in_range": result("sub_of_in_range", present, f"some(|difference|::sub({advanced}, n))", none),
        "present_value": missing("present_value", present, "some(t)"),
        "cannot_be_none": missing("cannot_be_none", present, none),
        "cannot_be_some": missing("cannot_be_some", absent, "some(t)"),
        "disjoint": missing("disjoint", none, "some(k)"),
        "guarded_definition": result("guarded_definition", "guarded(m, n)", "choose(|difference|::sub(n, m), some(|difference|::sub(m, n)), none())",
                                     "choose(|difference|::sub(n, m), none(), some(|difference|::sub(m, n)))"),
        "guarded_present": result("guarded_present", f"guarded({advanced}, n)", present, none),
        "guarded_absent": result("guarded_absent", f"guarded(m, {past})", absent, some_zero),
    }
    def port(name, wrapper, methods, axioms):
        upstream = f"_private.{module}.0.Nat.{name}" if "._proof_" in name else "Nat." + name
        return Port(upstream, "MathlibPartialSubtraction", "PartialSubtraction." + wrapper,
                    [checks[m] for m in methods.split()], source_directory="arithmetic/natural/multiplication",
                    source_name="partial_subtraction.omg", source_dependencies=("law.omg", "subtraction.omg"),
                    mathlib_module=module, axiom_dependencies=axioms, replay=False)
    yield port("ppred_eq_none", "ppred_eq_none", "pred_is_none none_is_pred", ('propext',))
    yield port("ppred_eq_none._simp_1", "ppred_eq_none_simp_1", "pred_is_none none_is_pred", ('propext',))
    yield port("ppred_eq_pred", "ppred_eq_pred", "pred_of_positive", ())
    yield port("ppred_eq_some", "ppred_eq_some", "pred_is_some some_is_pred", ())
    yield port("ppred_eq_some._simp_1", "ppred_eq_some_simp_1", "pred_is_some some_is_pred", ('propext',))
    yield port("ppred_succ", "ppred_succ", "pred_succ", ())
    yield port("ppred_zero", "ppred_zero", "pred_zero", ())
    yield port("pred_eq_ppred", "pred_eq_ppred", "pred_default", ())
    yield port("psub'.eq_1", "psubGuarded_eq_1", "guarded_definition", ())
    yield port("psub'_eq_psub", "psubGuarded_eq_psub", "guarded_present guarded_absent", ('propext', 'Classical.choice', 'Quot.sound'))
    yield port("psub.eq_1", "psub_eq_1", "sub_zero", ())
    yield port("psub.eq_2", "psub_eq_2", "sub_succ", ())
    yield port("psub_add", "psub_add", "sub_add", ('propext', 'Quot.sound'))
    yield port("psub_eq_none", "psub_eq_none", "out_of_range cannot_be_none", ('propext', 'Classical.choice', 'Quot.sound'))
    yield port("psub_eq_some", "psub_eq_some", "in_range present_value cannot_be_some", ('propext', 'Quot.sound'))
    yield port("psub_eq_sub", "psub_eq_sub", "sub_of_in_range", ('propext', 'Quot.sound'))
    yield port("psub_succ", "psub_succ", "sub_succ", ())
    yield port("psub_zero", "psub_zero", "sub_zero", ())
    yield port("sub_eq_psub", "sub_eq_psub", "sub_default", ())
    yield port("psub_eq_none._proof_1_1", "psub_eq_none_proof_1_1", "disjoint cannot_be_some", ('propext', 'Classical.choice', 'Quot.sound'))

    symmetric = "psub_eq_some._simp_1_3"
    original = "reverse_pair::<v>(p(a), p(b), q, select));"
    wrong = "reverse_pair::<v>(p(b), p(a), q, select));"
    proof_clause = "): q = same(p, q, reverse_pair::<v>(p(a), p(b), q, choose));"
    controls = [NegativeControl(original, wrong, ("mathematical declaration `reverse_data`", "ArgumentTypeMismatch")),
                NegativeControl(proof_clause, proof_clause.replace("): q =", "): p(a) ="),
                                ("mathematical declaration `reverse_proof`", "TypeMismatch"))]
    yield Port(f"_private.{module}.0.Nat.{symmetric}", "MathlibPartialSubtraction",
               "PartialSubtraction.psub_eq_some_simp_1_3", controls, source_directory="logic/equality/transport",
               mathlib_module=module, axiom_dependencies=("propext",), replay=False)


def integer_square_order_ports():
    ty, zero = "|nat|::Nat", "|nat|::Nat::Zero"
    def eq(a, b):
        return f"|proof|::Identity::<{ty}>({a}, {b})"
    def square(a):
        return f"|nat|::mul({a}, {a})"
    def add(a, b):
        return f"|nat|::add({a}, {b})"
    def control(machine, old, new, reason="no available equality proves"):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))
    def port(name, wrapper, controls):
        return Port("Int." + name, "MathlibIntegerSquareOrder", "IntegerSquareOrder." + wrapper, controls,
                    source_directory="arithmetic/natural/multiplication", source_name="square_order.omg",
                    source_dependencies=("law.omg", "subtraction.omg", "integer_sqrt.omg"),
                    mathlib_module="Mathlib.Data.Int.Order.Lemmas",
                    axiom_dependencies=("propext", "Classical.choice", "Quot.sound"), replay=False)
    def premise(machine, required, conclusion, reason):
        return control(machine, f"requires {required}\nensures {conclusion}", f"ensures {conclusion}", reason)
    missing = "a cited law's premise is not established"
    equality, squared = eq("a", "b"), eq(square("a"), square("b"))
    equals = [premise("equal_squares", equality, squared, "no available equality proves"),
              premise("equal_roots", squared, equality, missing)]
    yield port("natAbs_eq_iff_mul_self_eq", "eqIff", equals)

    reflected = eq("b", add("a", f"root_gain({square('a')}, d)"))
    forward = eq(square(add("a", "d")), add(square("a"), "square_gain(a, d)"))
    ordered = [control("squares_preserve_order", forward, eq(square(add("a", "d")), square("a"))),
               premise("squares_reflect_order", eq(square("b"), add(square("a"), "d")), reflected, missing)]
    yield port("natAbs_le_iff_mul_self_le", "leIff", ordered)
    yield port("natAbs_lt_iff_mul_self_lt", "ltIff", ordered + equals)

    fi = "floor_input(k, r)"
    nonnegative = eq(f"|sqrt|::neg(s, {fi})", zero)
    inside_square = eq("|sqrt|::twice(k)", add("g", "r"))
    absolute_bound = eq(f"|sqrt|::isqrt(s, {fi})", add("a", "d"))
    for operation, theorem, wrapper, power in [
        ("square", "abs_le_sqrt", "absSqrt", square("a")),
        ("power", "abs_le_sqrt_iff_sq_le", "absSqrtPow", "|nat|::pow(a, |sqrt|::next(|sqrt|::one()))"),
    ]:
        machine = operation + "_bound_of_root"
        bounds = [nonnegative, inside_square, absolute_bound]
        claim = "ensures " + eq(f"|sqrt|::pos(s, {fi})", add(power, add("square_gain(a, d)", "r")))
        full = "requires " + ",\n        ".join(bounds) + "\n" + claim
        controls = [control(machine, full, "requires " + ",\n        ".join(bounds[:i] + bounds[i+1:]) + "\n" + claim,
                            missing) for i in range(len(bounds))]
        backwards = "root_bound_of_" + operation
        positive_square = eq("|sqrt|::pos(s, n)", add(power, "d"))
        sign = eq("|sqrt|::neg(s, n)", zero)
        controls.append(control(backwards, f"requires {sign},\n        {positive_square}\n",
                                f"requires {sign}\n", missing))
        yield port(theorem, wrapper, controls)


def integer_unit_product_ports():
    module = "Mathlib.Algebra.Group.Int.Units"
    nat, zero, one = "|nat|::Nat", "|nat|::Nat::Zero", "|natural|::one()"
    def eq(a, b):
        return f"|proof|::Identity::<{nat}>({a}, {b})"
    def act(s, t):
        return f"|signed|::act({s}, {t})"
    def part(f, s, a):
        return f"|signed|::{f}({s}, {a})"
    def product(s, a, t, b, p):
        return [eq(part(f, act(s, t), f"|nat|::mul({a}, {b})"), part(f, p, one))
                for f in ("positive", "negative")]
    def omit(machine, names, assumptions, index, reason="a cited law's premise"):
        args = ", ".join(f"{a}: {nat}" for a in names.split())
        prefix = f"public machine {machine}({args})\n"
        before = prefix + "requires " + ",\n        ".join(assumptions) + "\n"
        kept = assumptions[:index] + assumptions[index+1:]
        after = prefix + ("requires " + ",\n        ".join(kept) + "\n" if kept else "")
        return NegativeControl(before, after, (f"cannot prove ensures contract for `{machine}`", reason))
    def wrong(machine, actual, expected, changed):
        return NegativeControl(eq(actual, expected), eq(actual, changed),
                               (f"cannot prove ensures contract for `{machine}`", "no available equality proves"))

    tag = "|signed|::sign(s)"
    flipped = "|signed|::flip(s)"
    positive = product("s", "a", "t", "b", zero)
    negative = product("s", "a", "t", "b", one)
    inverse = product("s", "n", "t", "m", zero)
    classify = omit("unit_coordinates", "s n t m", inverse, 0)
    self_inverse = omit("one_magnitude_is_unit", "s n", [eq("n", one)], 0)
    positive_factors = omit("positive_product", "s a t b", positive, 0)
    negative_factors = omit("negative_product", "s a t b", negative, 1)
    same = [eq("a", one), eq("b", one), eq("|signed|::sign(t)", tag)]
    opposite = same[:2] + [eq("|signed|::sign(t)", flipped)]
    multiply_same = [omit("multiply_same", "s a t b", same, i) for i in (0, 2)]
    multiply_opposite = [omit("multiply_opposites", "s a t b", opposite, i) for i in (0, 2)]
    sign_contract = ("public machine opposite_or_equal(s: |nat|::Nat, t: |nat|::Nat)\nensures "
                     + eq("|signed|::sign(t)", f"|sqrt|::choose({act('s', 't')}, {tag}, {flipped})"))
    force_same_sign = NegativeControl(sign_contract, sign_contract.split("\n")[0] + "\nensures "
                                      + eq("|signed|::sign(t)", tag),
                                      ("cannot prove ensures contract for `opposite_or_equal`", "no available equality proves"))
    compare = [classify, force_same_sign]
    sum_result = "pair_in_either_order(s, t, u, v)"
    sum_checks = [wrong("equal_unit_sums", "equal_counts(s, t, u, v)", sum_result, fixed_order)
                  for fixed_order in ["same_pair(s, t, u, v)", "same_pair(s, t, v, u)"]]
    abs_inputs = [eq(part(f, "s", "n"), part(f, "t", "m")) for f in ("positive", "negative")]
    absolute = [omit("absolute_reverse", "s n t m", abs_inputs, i) for i in (0, 1)]
    absolute.append(omit("absolute_forward", "s n m", [eq("n", "m")], 0, "no available equality proves"))
    natural = [omit("natural_unit_from_integer", "n t m", product(zero, "n", "t", "m", zero), 0),
               omit("integer_unit_from_natural", "n m", [eq("|nat|::mul(n, m)", one)], 0)]
    def port(name, wrapper, checks, axioms, private=False):
        upstream = ("_private." + module + ".0." if private else "") + "Int." + name
        return Port(upstream, "MathlibIntegerUnitProducts", "IntegerUnitProducts." + wrapper, checks,
                    source_directory="arithmetic/natural/multiplication", source_name="unit_product.omg",
                    source_dependencies=("law.omg", "subtraction.omg", "add_cancel.omg", "units.omg",
                                         "integer_associated.omg", "integer_sqrt.omg", "unit_classification.omg"),
                    mathlib_module=module, axiom_dependencies=axioms, replay=False)
    yield port("IsUnit.natAbs_eq", "IsUnit_natAbs_eq", [classify], ('propext', 'Classical.choice'))
    yield port("eq_of_mul_eq_one", "eq_of_mul_eq_one", [omit("equal_integer_factors", "s a t b", positive, 0)], ('propext', 'Classical.choice', 'Quot.sound'))
    yield port("eq_one_or_neg_one_of_mul_eq_neg_one", "eq_one_or_neg_one_of_mul_eq_neg_one", [negative_factors], ('propext', 'Classical.choice'))
    yield port("eq_one_or_neg_one_of_mul_eq_neg_one'", "eq_one_or_neg_one_of_mul_eq_neg_oneBoth", [negative_factors], ('propext', 'Classical.choice'))
    yield port("eq_one_or_neg_one_of_mul_eq_one", "eq_one_or_neg_one_of_mul_eq_one", [positive_factors], ('propext', 'Classical.choice'))
    yield port("eq_one_or_neg_one_of_mul_eq_one'", "unitFactors", [positive_factors], ('propext', 'Classical.choice', 'Quot.sound'))
    yield port("isUnit_add_isUnit_eq_isUnit_add_isUnit", "unitSums", [classify] + sum_checks, ('propext', 'Classical.choice', 'Quot.sound'))
    yield port("isUnit_eq_one_or", "isUnit_eq_one_or", [classify], ('propext', 'Classical.choice'))
    yield port("isUnit_eq_or_eq_neg", "isUnit_eq_or_eq_neg", compare, ('propext', 'Classical.choice', 'Quot.sound'))
    yield port("isUnit_iff", "isUnit_iff", [classify, self_inverse], ('propext', 'Classical.choice'))
    yield port("isUnit_iff_natAbs_eq", "isUnit_iff_natAbs_eq", [classify, self_inverse], ('propext', 'Classical.choice'))
    yield port("isUnit_mul_self", "isUnit_mul_self", [omit("unit_square", "s n t m", inverse, 0)], ('propext', 'Classical.choice'))
    yield port("isUnit_ne_iff_eq_neg", "isUnit_ne_iff_eq_neg", compare, ('propext', 'Classical.choice'))
    yield port("mul_eq_neg_one_iff_eq_one_or_neg_one", "mul_eq_neg_one_iff_eq_one_or_neg_one", [negative_factors] + multiply_opposite, ('propext', 'Classical.choice'))
    yield port("mul_eq_one_iff_eq_one_or_neg_one", "unitProductIff", [positive_factors] + multiply_same, ('propext', 'Classical.choice', 'Quot.sound'))
    yield port("natAbs_of_isUnit", "natAbs_of_isUnit", [classify], ('propext', 'Classical.choice'))
    yield port("ofNat_isUnit", "ofNat_isUnit", natural, ('propext', 'Classical.choice'))
    yield port("ofNat_isUnit._simp_1", "ofNat_isUnit_simp_1", natural, ('propext', 'Classical.choice'))
    yield port("units_natAbs", "units_natAbs", [classify], ('propext',))
    yield port("isUnit_add_isUnit_eq_isUnit_add_isUnit._proof_1_1", "classifiedSums", sum_checks, ('propext', 'Classical.choice', 'Quot.sound'), private=True)
    yield port("isUnit_iff_natAbs_eq._simp_1_1", "isUnit_iff_natAbs_eq_simp_1_1", absolute, ('propext',), private=True)
    yield port("isUnit_iff_natAbs_eq._simp_1_2", "isUnit_iff_natAbs_eq_simp_1_2", [classify, self_inverse], ('propext', 'Classical.choice'), private=True)
    yield port("ofNat_isUnit._simp_1_1", "ofNat_isUnit_simp_1_1", [classify, self_inverse], ('propext', 'Classical.choice'), private=True)


def integer_unit_classification_ports():
    module = "Mathlib.Algebra.Ring.Int.Units"
    zero, one = "|nat|::Nat::Zero", "|natural|::one()"
    def eq(a, b):
        return f"|proof|::Identity::<|nat|::Nat>({a}, {b})"
    def component(name, sign, magnitude):
        return f"|signed|::{name}({sign}, {magnitude})"
    sign, product = "|signed|::act(s, t)", "|nat|::mul(n, m)"
    possible = [eq(component(p, sign, product), bound) for p, bound in [("positive", one), ("negative", zero)]]
    claim = "ensures " + eq("n", one)
    before = "requires " + ",\n        ".join(possible) + "\n" + claim
    # A positive part of one already forces the negative part to zero.
    # Give the purported product magnitude two with either sign instead.
    double = f"|nat|::Nat::Succ {{ prev: {one} }}"
    parts = [component(p, sign, product) for p in ("positive", "negative")]
    classify = []
    for bounds in ((double, zero), (zero, double)):
        altered = ",\n        ".join(eq(p, value) for p, value in zip(parts, bounds))
        classify.append(NegativeControl(before, "requires " + altered + "\n" + claim,
                                        ("cannot prove ensures contract for `unit_magnitude`", "a cited law's premise")))
    conclusion = "ensures " + eq(component("positive", "s", "n"), component("positive", "|signed|::sign(s)", one))
    both_needed = "requires " + ",\n        ".join(possible) + "\n" + conclusion
    classify.append(NegativeControl(both_needed, "requires " + possible[1] + "\n" + conclusion,
                                    ("cannot prove ensures contract for `unit_classification`", "a cited law's premise")))
    opposite = "|signed|::flip(|signed|::act(s, |signed|::flip(t)))"
    wrong_sign = NegativeControl(eq(sign, opposite), eq(sign, "|signed|::act(s, |signed|::flip(t))"),
                                 ("cannot prove ensures contract for `opposite_unit`", "no available equality proves"))
    for name, wrapper, controls in [("units_eq_one_or", "twoValues", classify),
                                    ("units_ne_iff_eq_neg", "different", classify + [wrong_sign])]:
        yield Port("Int." + name, "MathlibIntegerUnitClassification", "IntegerUnitClassification." + wrapper,
                   controls, source_directory="arithmetic/natural/multiplication", source_name="unit_classification.omg",
                   source_dependencies=("law.omg", "units.omg", "subtraction.omg", "add_cancel.omg", "integer_associated.omg"),
                   mathlib_module=module, axiom_dependencies=("propext", "Classical.choice"), replay=False)

    same = "same: equal(a, b),\n    left_inv: equal(mul(x, a), e), right_inv: equal(mul(b, y), e)\n): equal(x, y)"
    project = "): equal(a, b) = same(equal(a, b), select_value"
    generic = [NegativeControl(same, same.replace("same: equal(a, b)", "same: equal(a, a)"),
                               ("mathematical declaration `inverse_unique`", "ArgumentTypeMismatch")),
               NegativeControl(project, project.replace("): equal(a, b) =", "): equal(a, x) ="),
                               ("mathematical declaration `value_projection`", "TypeMismatch"))]
    for prefix, wrapper in [("units_eq_one_or", "valueEquality"), ("units_ne_iff_eq_neg", "negativeValueEquality")]:
        yield Port(f"_private.{module}.0.Int.{prefix}._simp_1_1", "MathlibIntegerUnitClassification",
                   "IntegerUnitClassification." + wrapper, generic, source_directory="algebra/monoid/units_ext",
                   mathlib_module=module, axiom_dependencies=("propext",), replay=False)


def integer_ordered_unit_ports():
    zero, one = "|nat|::Nat::Zero", "|sqrt|::one()"
    def succ(x):
        return f"|sqrt|::next({x})"
    def equal(a, b):
        return f"|proof|::Identity::<|nat|::Nat>({a}, {b})"
    def part(name, sign, magnitude):
        return f"|unit|::{name}({sign}, {magnitude})"
    def control(machine, old, new, reason="no available equality proves"):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))
    def result(machine, a, b, wrong):
        return control(machine, equal(a, b), equal(a, wrong))
    def port(name, controls, quotient=False):
        axioms = ("propext", "Classical.choice") + (("Quot.sound",) if quotient else ())
        return Port("Int." + name, "MathlibIntegerOrderedUnits", "IntegerOrderedUnits." + name, controls,
                    source_directory="arithmetic/natural/multiplication", source_name="integer_unit_order.omg",
                    source_dependencies=("law.omg", "subtraction.omg", "integer_associated.omg", "integer_sqrt.omg", "square_order.omg"),
                    mathlib_module="Mathlib.Data.Int.Order.Units", axiom_dependencies=axioms, replay=False)

    witnesses = [equal(part(p, "s", "n"), part(p, "u", one)) for p in ("positive", "negative")]
    def drop_coordinate(machine, conclusion):
        original = "requires " + ",\n        ".join(witnesses) + "\nensures " + conclusion
        return [control(machine, original, "requires " + keep + "\nensures " + conclusion, "a cited law's premise")
                for keep in witnesses]
    normalize = "|unit|::sign(s)"
    backwards = result("one_magnitude_has_unit", part("positive", "s", "n"), part("positive", normalize, one),
                       part("positive", "|unit|::flip(s)", one))
    yield port("isUnit_iff_abs_eq", drop_coordinate("unit_has_magnitude_one", equal("n", one)) + [backwards])
    two = succ(one)
    square = f"|nat|::pow(n, {two})"
    power_sign = f"signed_power(s, {two})"
    yield port("isUnit_sq", drop_coordinate("square_of_unit", equal(part("positive", power_sign, square), one)))

    both = "|unit|::act(s, s)"
    yield port("units_mul_self", [result("self_product", both, zero, one)])
    power_control = result("self_power", power_sign, zero, one)
    for name in ("units_sq", "units_pow_two"):
        yield port(name, [power_control])
    yield port("units_inv_eq_self", [result("inverse_sign", f"|unit|::unit_between(s, {zero})", normalize, "|unit|::flip(s)")])
    quotient = f"|unit|::act(s, |unit|::unit_between(t, {zero}))"
    yield port("units_div_eq_mul", [result("div_is_product", quotient, "|unit|::act(s, t)", "|unit|::flip(|unit|::act(s, t))")])
    magnitude = f"|nat|::mul({one}, {one})"
    yield port("units_coe_mul_self", [result("square_of_unit_value", part("positive", both, magnitude), one, zero),
                                     result("square_of_unit_value", part("negative", both, magnitude), zero, one)])
    yield port("units_pow_eq_pow_mod_two", [result("power_mod_two", "signed_power(s, n)", "signed_power(s, parity(n))", zero)])
    base = f"signed_power({one}, n)"
    magnitude = f"|nat|::pow({one}, n)"
    total = f"|nat|::add({part('positive', base, magnitude)}, {part('negative', base, magnitude)})"
    yield port("neg_one_pow_ne_zero", [result("negative_one_power_nonzero", total, one, zero)], True)

    three = succ(two)
    nonzero = equal("n", succ("k"))
    for op, cap, lhs in [("le_three", three, square), ("lt_four", succ(three), succ(square))]:
        bounded = equal(cap, f"|nat|::add({lhs}, g)")
        before = f"requires {bounded},\n        {nonzero}\n"
        machine = "nonzero_square_" + op
        bounds = [control(machine, before, "requires " + keep + "\n", "a cited law's premise")
                  for keep in (bounded, nonzero)]
        yield port("sq_eq_one_of_sq_" + op, bounds, True)


def integer_sqrt_ports():
    zero = "|nat|::Nat::Zero"
    def control(machine, old, new, reason="no available equality proves"):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))
    def eq(a, b):
        return f"|proof|::Identity::<|nat|::Nat>({a}, {b})"
    def port(name, wrapper, controls, axioms=()):
        return Port("Int." + name, "MathlibIntegerSqrt", "IntegerSqrt." + wrapper, controls,
                    source_directory="arithmetic/natural/multiplication", source_name="integer_sqrt.omg",
                    source_dependencies=("law.omg", "subtraction.omg"), mathlib_module="Mathlib.Data.Int.Sqrt",
                    axiom_dependencies=axioms, replay=False)
    algebra = ("propext", "Classical.choice", "Quot.sound")
    result = eq("isqrt(s, n)", "root(pos(s, n))")
    yield port("sqrt.eq_1", "definition", [
        control("definition", result, eq("isqrt(s, n)", "root(n)")),
    ])
    result = eq(f"isqrt({zero}, square_value(s, k))", "k")
    yield port("sqrt_eq", "square", [
        control("sqrt_square", result, eq(f"isqrt({zero}, square_value(s, k))", "next(k)")),
        control("sqrt_square", "    root_of_product(k);\n}", "}"),
    ], algebra)
    signed = f"neg({zero}, isqrt(s, n))"
    yield port("sqrt_nonneg", "nonnegative", [
        control("nonnegative", eq(signed, zero), eq("neg(one(), isqrt(s, n))", zero)),
    ])
    for name, wrapper in [("sqrt_natCast", "natCast"), ("sqrt_ofNat", "ofNat")]:
        actual = f"isqrt({zero}, n)"
        yield port(name, wrapper, [control("nat_cast", eq(actual, "root(n)"), eq(actual, "next(root(n))"))])

    positive, negative = "pos(s, n)", eq("neg(s, n)", zero)
    witness, canonical = eq("square_value(t, k)", positive), eq("|nat|::mul(isqrt(s, n), isqrt(s, n))", positive)
    forward, reverse = f"requires {witness},\n        {negative}", f"requires {canonical},\n        {negative}"
    yield port("exists_mul_self", "existsSquare", [
        control("canonical_root", forward, "requires " + negative, "a cited law's premise is not established"),
        control("canonical_root", forward, "requires " + witness),
        control("square_witness", reverse, "requires " + negative),
        control("square_witness", reverse, "requires " + canonical),
        control("square_witness", eq("square_value(" + zero + ", isqrt(s, n))", positive),
                eq("square_value(" + zero + ", next(isqrt(s, n)))", positive)),
    ], algebra)


def positive_interval_ports():
    natural, sequence = "|list|::Nat", "|list|::NatList"
    zero = natural + "::Zero"
    def sub(a, b):
        return f"|list|::sub({a}, {b})"
    def equal(a, b, ty=natural):
        return f"|proof|::Identity::<{ty}>({a}, {b})"
    def control(machine, old, new, reason="no available equality proves"):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))
    def port(name, wrapper, controls):
        return Port("PNat." + name, "MathlibPositiveIntervals", "PositiveIntervals." + wrapper, controls,
                    source_directory="collections/list/ico", source_name="positive_intervals.omg",
                    source_dependencies=("law.omg",), mathlib_module="Mathlib.Data.PNat.Interval",
                    axiom_dependencies=("propext", "Classical.choice", "Quot.sound"), replay=False)

    for index, (shape, machine, lo, hi, card) in enumerate([
        ("Icc", "icc", "a", "next(b)", sub("next(next(b))", "next(a)")),
        ("Ico", "ico", "a", "b", sub("next(b)", "next(a)")),
        ("Ioc", "ioc", "next(a)", "next(b)", sub("next(b)", "next(a)")),
        ("Ioo", "ioo", "next(a)", "b", sub(sub("next(b)", "next(a)"), "one()")),
        ("uIcc", "iucc", "minimum(a, b)", "next(maximum(a, b))", "next(distance(next(a), next(b)))"),
    ]):
        indices, values = f"{machine}(a, b)", f"natural_{machine}(a, b)"
        up = equal(f"|list|::shift({indices}, one(), {zero})", values, sequence)
        down = equal(f"|list|::shift({values}, {zero}, one())", indices, sequence)
        yield port(f"map_subtype_embedding_{shape}", shape + "Map", [
            control("map_" + machine, up, up.replace("one()", zero)),
        ])
        yield port(f"{shape}_eq_finset_subtype", shape + "Subtype", [
            control("subtype_" + machine, down, down.replace("one()", zero)),
        ])
        cardinality = equal(f"|list|::length({indices})", card)
        counts = [control("card_" + machine, cardinality, equal(f"|list|::length({indices})", f"next({card})"))]
        yield port("card_" + shape, shape + "Card", counts)
        yield port("card_fintype_" + shape, shape + "Fintype", counts)
        if shape != "uIcc":
            lower, upper = equal(sub(lo, "x"), zero), equal(sub("next(x)", hi), zero)
            member = equal(f"member({lo}, {hi}, x)", zero)
            premise = f"requires {lower},\n        {upper}\nensures {member}"
            controls = [
                control("bounds_" + machine, f"requires {member}\n", "", "a cited law's premise is not established"),
                control("member_" + machine, premise, f"requires {lower}\nensures {member}"),
                control("member_" + machine, premise, f"requires {upper}\nensures {member}"),
            ]
            yield port(f"instLocallyFiniteOrder._proof_{9+index}", shape + "Mem", controls)


def positive_nonzero_ports():
    module = "Mathlib.Algebra.Order.Monoid.PNat"
    zero, one = "|nat|::Nat::Zero", "|pnat|::one()"
    def equal(a, b):
        return f"|proof|::Identity::<|nat|::Nat>({a}, {b})"
    def sub(a, b):
        return f"|difference|::sub({a}, {b})"
    def control(machine, old, new, reason="no available equality proves"):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))
    def port(suffix, wrapper, controls, axioms=("propext", "Classical.choice", "Quot.sound"), private=False):
        name = "PNat.equivNonZeroDivisorsNat" + suffix
        if private:
            name = f"_private.{module}.0.{name}"
        return Port(name, "MathlibNonzeroDivisors", "NonzeroDivisors." + wrapper, controls,
                    source_directory="arithmetic/natural/multiplication", source_name="nonzero_divisors.omg",
                    source_dependencies=("law.omg", "subtraction.omg", "positive_naturals.omg"),
                    mathlib_module=module, axiom_dependencies=axioms, replay=False)

    product_controls = []
    for direction, factors in [("left", "to_divisor(k), b"), ("right", "b, to_divisor(k)")]:
        original = equal(f"zero_test(|nat|::mul({factors}))", "zero_test(b)")
        product_controls.append(control("zero_product_" + direction, original, original.replace("to_divisor(k)", zero)))
    yield port("._proof_1", "divisor", product_controls)
    strict = equal(sub(one, "d"), zero)
    one_factor = equal(f"zero_test(|nat|::mul(d, {one}))", zero)
    yield port("._proof_3", "positive", [
        control("divisor_is_positive", "requires " + one_factor + "\n", "", "a cited law's premise is not established"),
        control("divisor_is_positive", f"requires {one_factor}\nensures {strict}",
                f"requires {one_factor}\nensures " + equal(sub(one, "d"), one)),
    ], ("propext", "Quot.sound"))

    for suffix, wrapper, machine, lhs, rhs, changed in [
        ("_apply_coe", "castForward", "cast_forward", "to_divisor(k)", "|pnat|::value(k)", "k"),
        ("._proof_4", "leftInverse", "left_inverse", "to_positive_index(to_divisor(k))", "k", "|pnat|::value(k)"),
        ("_symm_apply_coe", "castBackward", "cast_backward", "|pnat|::value(to_positive_index(d))", "d", "|pnat|::value(d)"),
        ("._proof_5", "rightInverse", "right_inverse", "to_divisor(to_positive_index(d))", "d", "|pnat|::value(d)"),
        ("._proof_6", "mul", "preserve_mul", "to_divisor(product_index(a, b))", "|nat|::mul(to_divisor(a), to_divisor(b))",
         "|nat|::add(to_divisor(a), to_divisor(b))"),
    ]:
        claim = "ensures " + equal(lhs, rhs)
        controls = [control(machine, claim, "ensures " + equal(lhs, changed))]
        if wrapper in ("castBackward", "rightInverse"):
            premise = "requires " + equal("d", "|pnat|::value(w)")
            reason = "a cited law's premise is not established" if wrapper == "rightInverse" else "no available equality proves"
            controls.append(control(machine, premise + "\n" + claim, claim, reason))
        yield port(suffix, wrapper, controls)

    on_indices = equal(sub("a", "b"), zero)
    on_values = equal(sub("to_divisor(a)", "to_divisor(b)"), zero)
    nonzero = equal("zero_test(d)", zero)
    for suffix, wrapper, private, pairs in [
        ("._proof_7", "le", False, [("preserve_order", on_indices, on_values), ("reflect_order", on_values, on_indices)]),
        ("._simp_2", "positiveNonzero", True, [("positive_of_nonzero", nonzero, strict), ("nonzero_of_positive", strict, nonzero)]),
    ]:
        controls = [control(machine, f"requires {premise}\nensures {result}", f"ensures {result}")
                    for machine, premise, result in pairs]
        deps = ("propext",) if private else ("propext", "Classical.choice", "Quot.sound")
        yield port(suffix, wrapper, controls, deps, private)


def positive_coercion_ports():
    module = "Mathlib.Tactic.PNatToNat"
    zero, one = "|nat|::Nat::Zero", "|pnat|::one()"
    def value(n):
        return f"|pnat|::value({n})"
    def sub(a, b):
        return f"|difference|::sub({a}, {b})"
    def eq(a, b):
        return f"|proof|::Identity::<|nat|::Nat>({a}, {b})"
    def control(machine, old, new):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`",
                                          "no available equality proves"))
    def port(name, wrapper, controls, private=False, arithmetic=False):
        upstream = f"{module}.{name}"
        if private:
            upstream = f"_private.{module}.0.{upstream}"
        return Port(upstream, "MathlibPositiveCoercions", "PositiveCoercions." + wrapper, controls,
                    source_directory="arithmetic/natural/multiplication", source_name="positive_coercions.omg",
                    source_dependencies=("law.omg", "subtraction.omg", "positive_naturals.omg"), mathlib_module=module,
                    axiom_dependencies=("propext", "Classical.choice", "Quot.sound") if arithmetic else ("propext",),
                    replay=False)

    for rel, name in [("eq", "coe_inj"), ("le", "coe_le_coe"), ("lt", "coe_lt_coe")]:
        a, b = value("a") if rel == "lt" else "a", "b"
        index, cast = (a, b), (value(a), value(b))
        if rel != "eq":
            index, cast = (sub(*index), zero), (sub(*cast), zero)
        controls = []
        for suffix, premise, conclusion in [("cast", index, cast), ("of_cast", cast, index)]:
            machine = f"{rel}_{suffix}"
            requirement = "requires " + eq(*premise) + "\n"
            result = "ensures " + eq(*conclusion)
            controls.append(control(machine, requirement + result, result))
            controls.append(control(machine, result, "ensures " + eq(conclusion[0], value(conclusion[1]))))
        yield port(name, rel + "Iff", controls)
        yield port(name + "._simp_1", rel + "Prop", controls)
        if rel == "lt":
            yield port("sub_coe._simp_1_1", "privateLt", controls, private=True)

    difference = sub(value("a"), value("b"))
    result = "ensures " + eq(f"clamp({difference})", value(sub(sub(value("a"), one), value("b"))))
    yield port("sub_coe", "subCast", [
        control("sub_cast", result, "ensures " + eq(f"clamp({difference})", difference)),
        control("sub_cast", f"    pred_difference({value('a')}, {value('b')});", ""),
    ], arithmetic=True)
    adjusted = value(sub(sub("a", one), "b"))
    for suffix, wrapper, machine, condition, left in [
        ("2", "whenLt", "sub_when_lt", value("w"), sub("a", "b")),
        ("3", "whenNotLt", "sub_when_not_lt", zero, one),
    ]:
        required = "requires " + eq(sub("a", "b"), condition) + "\n"
        conclusion = "ensures " + eq(left, adjusted)
        yield port("sub_coe._proof_1_" + suffix, wrapper, [
            control(machine, required + conclusion, conclusion),
            control(machine, conclusion, "ensures " + eq(left, value(adjusted))),
        ], private=True, arithmetic=True)


def positive_natural_ports():
    zero = "|nat|::Nat::Zero"
    def control(machine, old, new):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`",
                                          "no available equality proves"))
    def port(name, wrapper, controls):
        equiv = name.startswith("Equiv.")
        return Port(name, "MathlibPositiveNaturals", "PositiveNaturals." + wrapper, controls,
                    source_directory="arithmetic/natural/multiplication", source_name="positive_naturals.omg",
                    source_dependencies=("law.omg", "subtraction.omg"),
                    mathlib_module="Mathlib.Data.PNat.Equiv" if equiv else "Mathlib.Order.SuccPred.PNat",
                    axiom_dependencies=("Quot.sound",) if equiv else ("propext",), replay=False)

    for name, wrapper, machine, before, after in [
        ("Equiv.pnatEquivNat_apply", "forward", "forward_is_pred", "forward(k), |difference|::pred(value(k))",
         "forward(k), value(k)"),
        ("Equiv.pnatEquivNat_symm_apply", "backward", "backward_is_succ",
         "backward(n), |nat|::Nat::Succ { prev: n }", "backward(n), n"),
        ("PNat.succ_eq_add_one", "succAddOne", "succ_eq_add_one", "order_succ(k), plus_one(k)", "order_succ(k), value(k)"),
        ("PNat.instSuccAddOrder._proof_1", "succReflexive", "successor_reflexive", "order_succ(k), order_succ(k)",
         "order_succ(k), value(k)"),
        ("PNat.instSuccOrder._proof_1", "oneNonzero", "one_is_nonzero", f"sub(one(), |nat|::add({zero}, one()))",
         f"sub(one(), |nat|::add({zero}, {zero}))"),
        ("PNat.instNoMaxOrder", "noMax", "no_maximum", "value(k) }, value(larger_index(k))",
         "value(k) }, value(k)"),
    ]:
        yield port(name, wrapper, [control(machine, before, after)])

    controls = []
    for source, target in [("succ_le", "plus_one_le"), ("plus_one_le", "succ_le")]:
        machine = f"{source}_implies_{target}"
        claim = f"{target}(a, b), {zero}"
        controls.extend([control(machine, f"requires |proof|::Identity::<|nat|::Nat>({source}(a, b), {zero})\n", ""),
                         control(machine, f"ensures |proof|::Identity::<|nat|::Nat>({claim})",
                                 f"ensures |proof|::Identity::<|nat|::Nat>({target}(b, a), {zero})")])
    yield port("PNat.instSuccOrder._proof_2", "compareSelf", controls)


def first_prime_ports():
    words = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten", "eleven"]
    def numeral(i):
        return words[i] + "()" if i else "|nat|::Nat::Zero"
    for rank, (prime, composite) in enumerate([(2, 1), (3, 4), (5, 4), (7, 6), (11, 10)]):
        number, index = numeral(prime), numeral(rank)
        statement = (f"is_prime({number}), one()),\n"
                     f"        |proof|::Identity::<|nat|::Nat>(prime_count({number}), {index})")
        refused = (f"cannot prove ensures contract for `rank_{words[rank]}`", "no available equality proves")
        yield Port(f"Nat.nth_prime_{words[rank]}_eq_{words[prime]}", "MathlibFirstPrimes",
                   f"FirstPrimes.rank{words[rank].title()}", [
                       NegativeControl(statement, statement.replace(number, numeral(composite)), refused),
                       NegativeControl(statement, statement.removesuffix(index + ")") + numeral(rank+1) + ")", refused),
                   ], source_directory="arithmetic/natural/multiplication", source_name="prime_ranks.omg",
                   source_dependencies=("law.omg",), mathlib_module="Mathlib.Data.Nat.Prime.Nth",
                   axiom_dependencies=("propext", "Classical.choice", "Quot.sound"), replay=False)


def integer_nat_abs_ports():
    module = "Mathlib.Data.Int.NatAbs"
    zero = "|nat|::Nat::Zero"
    def missing(machine, old, new="", reason="no available equality proves the stated Identity"):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))
    def port(name, wrapper, controls, axioms):
        return Port(name, "MathlibIntNatAbs", "IntNatAbs." + wrapper, controls,
                    source_directory="arithmetic/natural/multiplication", source_name="integer_absolute.omg",
                    source_dependencies=("law.omg", "subtraction.omg", "distance.omg"),
                    mathlib_module=module, axiom_dependencies=axioms, replay=False)

    original = "nat_abs_hom(p, n), nat_abs(p, n)"
    yield port("Int.natAbsHom_apply", "homApply", [
        missing("hom_apply", original, "nat_abs_hom(p, n), |difference|::sub(p, n)"),
        missing("hom_apply", original, "nat_abs_hom(p, n), |difference|::sub(n, p)"),
        missing("same_representative", "requires |proof|::Identity::<|nat|::Nat>(|nat|::add(p, m), |nat|::add(q, n))\n",
                reason="a cited law's premise is not established"),
    ], ("propext",))

    for relation, wrapper, small, large in [("ge", "Ge", "b", "a"), ("le", "Le", "a", "b")]:
        machine = f"absolute_of_{relation}"
        premise = f"requires |proof|::Identity::<|nat|::Nat>(|difference|::sub({small}, {large}), {zero})\n"
        result = f"nat_abs(a, b), |difference|::sub({large}, {small})"
        controls = [
            missing(machine, result, f"nat_abs(a, b), |difference|::sub({small}, {large})"),
            missing(machine, premise, reason="a cited law's premise is not established"),
        ]
        name = f"Int.natAbs_natCast_sub_natCast_of_{relation}"
        axioms = ("propext", "Classical.choice", "Quot.sound")
        yield port(name, "of" + wrapper, controls, axioms)
        yield port(f"_private.{module}.0.{name}._proof_1_1", "private" + wrapper, controls, axioms)


def natural_unit_ports():
    zero, one = "|nat|::Nat::Zero", "one()"
    def equal(x, y):
        return f"|proof|::Identity::<|nat|::Nat>({x}, {y})"
    def port(name, wrapper, controls):
        return Port(f"Nat.{name}", "MathlibNatUnits", f"NatUnits.{wrapper}", controls,
                    source_directory="arithmetic/natural/multiplication", source_name="units.omg",
                    source_dependencies=("law.omg", "subtraction.omg", "add_cancel.omg"),
                    mathlib_module="Mathlib.Algebra.Group.Nat.Units", axiom_dependencies=("propext",), replay=False)
    def refusal(machine, old, new, reason="no available equality proves the stated Identity"):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))

    for bundled, wrapper, machine, iff, iff_wrapper, reverse, op, unit, wrong in [
        ("units_eq_one", "unitsEqOne", "units_eq_one", "isUnit_iff", "isUnitIff",
         "one_has_inverse", "|nat|::mul", one, zero),
        ("addUnits_eq_zero", "addUnitsEqZero", "add_units_eq_zero", "isAddUnit_iff", "isAddUnitIff",
         "zero_has_add_inverse", "|nat|::add", zero, one),
    ]:
        def products(inverse):
            return [f"{op}(n, {inverse})", f"{op}({inverse}, n)"]
        inverse_equations = ", ".join(equal(value, unit) for value in products("inverse"))
        fields = ", ".join(equal(value, unit) for value in ("n", "inverse"))
        premise, conclusion = f"requires {inverse_equations}", f"ensures {fields}"
        forward = [refusal(machine, premise + "\n", "", "a cited law's premise is not established")]
        # The canonical unit supplies a counterexample to either wrong component.
        for field in ("n", "inverse"):
            false = conclusion.replace(equal(field, unit), equal(field, wrong))
            forward.append(refusal(machine, premise + "\n" + conclusion, f"requires {fields}\n{false}"))
        yield port(bundled, wrapper, forward)
        witness = ", ".join(equal(value, unit) for value in products(unit))
        reverse_controls = [refusal(reverse, f"requires {equal('n', unit)}\nensures {witness}", f"ensures {witness}")]
        for good, bad in zip(products(unit), products(wrong)):
            reverse_controls.append(refusal(reverse, f"ensures {witness}", "ensures " + witness.replace(good, bad)))
        yield port(iff, iff_wrapper, forward + reverse_controls)


PORTS = (
    *natural_unit_ports(),
    *integer_nat_abs_ports(),
    *first_prime_ports(),
    *positive_natural_ports(),
    *positive_coercion_ports(),
    *positive_nonzero_ports(),
    *positive_interval_ports(),
    *integer_unit_product_ports(),
    *integer_unit_classification_ports(),
    *integer_ordered_unit_ports(),
    *integer_sqrt_ports(),
    *natural_square_root_ports(),
    *partial_subtraction_ports(),
    *integer_square_order_ports(),
    integer_associated_port(),
)
