"""Reference bindings and negative controls for arithmetic."""
from dataclasses import replace
from ..model import NegativeControl, Port


def natural_product_port(name, lean_theorem, original, false_conclusion, citation, axioms=()):
    diagnostic = (f"cannot prove ensures contract for `{name}`", "no available equality")
    return Port(
        f"Nat.{name}", "NatMultiplication", lean_theorem,
        [NegativeControl(original, false_conclusion, diagnostic), NegativeControl(citation, "", diagnostic)],
        source_directory="arithmetic/natural/multiplication", axiom_dependencies=axioms, replay=False,
    )


def natural_power_port(name, wrapper, operands, citation=None, axioms=()):
    machine = name.replace("'", "_prime")
    diagnostic = (f"cannot prove ensures contract for `{machine}`",)
    left, right = operands
    original = f"ensures |proof|::Identity::<Nat>({left}, {right})"
    false = f"ensures |proof|::Identity::<Nat>({left}, Nat::Zero)"
    controls = [NegativeControl(original, false, diagnostic)]
    if citation:
        controls.append(NegativeControl(citation, "", diagnostic))
    return Port(f"Nat.{name}", "NatPowers", wrapper, controls, source_directory="arithmetic/natural/multiplication",
                axiom_dependencies=axioms, replay=False)


def natural_add_cancellation_ports():
    zero = "|nat|::Nat::Zero"
    def succ(term):
        return f"|nat|::Nat::Succ {{ prev: {term} }}"
    def add(left, right):
        return f"|nat|::add({left}, {right})"
    def sub(left, right):
        return f"|difference|::sub({left}, {right})"
    def equal(left, right):
        return f"|proof|::Identity::<|nat|::Nat>({left}, {right})"
    def refusal(machine, original, replacement, reason="no available equality proves the stated Identity"):
        return NegativeControl(original, replacement, (f"cannot prove ensures contract for `{machine}`", reason))
    def port(name, wrapper, controls, axioms=()):
        return Port(f"Nat.{name}", "NatAddCancellation", wrapper, controls, source_name="add_cancel.omg",
                    source_directory="arithmetic/natural/multiplication", source_dependencies=("law.omg", "subtraction.omg"),
                    axiom_dependencies=axioms, replay=False)

    one = succ(zero)
    for name, wrapper, left, right, citation, axioms in [
        ("add_zero", "addZero", add("n", zero), "n", None, ()),
        ("add_one", "addOne", add("n", one), succ("n"), None, ()),
        ("add_succ", "addSucc", add("n", succ("m")), succ(add("n", "m")), None, ()),
        ("one_add", "oneAdd", add(one, "n"), succ("n"), f"|nat|::add_comm({one}, n);", ()),
        ("one_add_sub_one", "oneAddSubOne", sub(add(one, "n"), one), "n",
         f"|difference|::add_sub_cancel_left({one}, n);", ("propext",)),
    ]:
        controls = [refusal(name, equal(left, right), equal(left, succ(right)))]
        if citation:
            controls.append(refusal(name, citation, ""))
        yield port(name, wrapper, controls, axioms)

    for side, summed_a, summed_b, subtract_args in [
        ("left", add("k", "a"), add("k", "b"), ["k, a", "k, b"]),
        ("right", add("a", "k"), add("b", "k"), ["a, k", "b, k"]),
    ]:
        name = f"add_{side}_cancel"
        sums, values = equal(summed_a, summed_b), equal("a", "b")
        forward = f"requires {sums}\nensures {values}"
        missing_premise = "a cited law's premise is not established at its citation"
        premise = refusal(name, forward, f"ensures {values}", missing_premise)
        result = refusal(name, forward, f"requires {sums}\nensures {equal('a', succ('b'))}")
        controls = [premise, result]
        for args in subtract_args:
            controls.append(refusal(name, f"|difference|::add_sub_cancel_{side}({args});", "", missing_premise))
        controls.append(refusal(name, f"chain_equality(a, {sub(summed_b, 'k')}, b);", ""))
        yield port(name, f"add{side.title()}Cancel", controls, ("propext",))

        reverse_name = f"add_{side}_of_equal"
        reverse = f"requires {values}\nensures {sums}"
        yield port(name + "_iff", f"add{side.title()}CancelIff", [
            premise, result,
            refusal(reverse_name, reverse, f"ensures {sums}"),
            refusal(reverse_name, reverse, f"requires {values}\nensures {equal(summed_a, succ(summed_b))}"),
        ], ("propext",))


def natural_equivalence_ports():
    zero, one = "|nat|::Nat::Zero", "one()"
    twice = "|nat|::mul(two(), n)"
    def succ(value):
        return f"|nat|::Nat::Succ {{ prev: {value} }}"
    def wrong(machine, left, right, changed):
        equation = f"|proof|::Identity::<|nat|::Nat>({left}, {right})"
        return NegativeControl(equation, f"|proof|::Identity::<|nat|::Nat>({left}, {changed})",
                               (f"cannot prove ensures contract for `{machine}`", "no available equality proves"))
    def port(name, wrapper, controls):
        return Port("Equiv." + name, "MathlibNaturalEquivalences", "NaturalEquivalences." + wrapper, controls,
                    source_directory="arithmetic/natural/multiplication", source_name="natural_equivalences.omg",
                    source_dependencies=("law.omg",), mathlib_module="Mathlib.Logic.Equiv.Nat",
                    axiom_dependencies=("propext", "Quot.sound"), replay=False)

    pair, summed = "boolProdNatEquivNat", "natSumNatEquivNat"
    pair_forward, sum_forward, recovered = [], [], []
    for case, tag, opposite, value, changed in [
        ("even", zero, one, twice, succ(twice)), ("odd", one, zero, succ(twice), twice),
    ]:
        encoded = f"encode({tag}, n)"
        pair_forward.append(wrong(f"encode_{case}", encoded, value, changed))
        sum_forward.append(wrong(f"encode_sum_{case}", f"encode_sum({tag}, n)", value, changed))
        recovered.extend([wrong(f"decode_{case}", f"parity({encoded})", tag, opposite),
                          wrong(f"decode_{case}", f"half({encoded})", "n", succ("n"))])
    yield port(pair + "_apply", "pairApply", pair_forward)
    yield port(summed + "_apply", "sumApply", sum_forward)
    yield port(pair + "._proof_1", "pairLeft", recovered)
    yield port(pair + "._proof_3", "pairLeftCurried", recovered)
    yield port(pair + "._proof_4", "pairRight", [
        wrong("round_trip", "encode(parity(n), half(n))", "n", succ("n")),
        NegativeControl("next_encoding(parity(prev), half(prev)); ", "",
                        ("cannot prove ensures contract for `round_trip`", "no available equality proves")),
    ])
    for name, wrapper, prefix in [(pair, "pairSymm", "pair"), (summed, "sumSymm", "sum")]:
        tag = wrong(prefix + "_coordinates", f"{prefix}_tag(n)", "parity(n)", "toggle(parity(n))")
        if prefix == "sum":
            # The tag lemma and the registered conjunction share one equation.
            tag = replace(tag, original=tag.original + ",", replacement=tag.replacement + ",")
        payload = wrong(prefix + "_coordinates", f"{prefix}_payload(n)", "half(n)", succ("half(n)"))
        yield port(name + "_symm_apply", wrapper, [tag, payload])


def nonzero_natural_cast_ports():
    module = "Mathlib.Data.Nat.Cast.NeZero"
    def false(old, new):
        return NegativeControl(old, new, ("ArgumentTypeMismatch",))
    cast_ne = false("is_zero: eq(x, zero)", "is_zero: eq(zero, zero)")
    reflect = false("same: eqn(n, z)", "same: eqn(n, n)")
    zero = false("cast_zero: eqr(cast(z), zero), F: |proof|::Strict<w>,\n    nonzero:",
                 "cast_zero: eqr(zero, zero), F: |proof|::Strict<w>,\n    nonzero:")
    positive = false("nonzero: eq(n, z) -> F, absurd: F -> Q, witness:",
                     "nonzero: eq(n, s(z)) -> F, absurd: F -> Q, witness:")
    stronger_bound = false("absurd: F -> Q, witness: (k: N) -> eq(n, s(k)) -> Q",
                           "absurd: F -> Q, witness: (k: N) -> eq(n, s(s(k))) -> Q")
    order_axioms = ("propext", "Classical.choice", "Quot.sound")
    for name, wrapper, controls, axioms in [
        ("NeZero.natCast_ne", "cast_ne", [cast_ne], ()),
        ("NeZero.of_neZero_natCast", "reflect_nonzero", [reflect, zero], ()),
        ("NeZero.one_le", "one_le", [positive, stronger_bound], order_axioms),
        ("NeZero.pos_of_neZero_natCast", "positive_of_cast", [reflect, zero, positive, stronger_bound], ()),
        (f"_private.{module}.0.NeZero.one_le._proof_1_1", "private_one_le", [positive, stronger_bound], order_axioms),
    ]:
        yield Port(name, "MathlibNonzeroNaturalCast", "NonzeroNaturalCast." + wrapper, controls,
                   mathlib_module=module, source_directory="arithmetic/natural/nonzero_cast", source_name="law.omg",
                   axiom_dependencies=axioms, replay=False)


def natural_type_tag_ports():
    module = "Mathlib.Algebra.Group.Nat.TypeTags"
    for name, wrapper, machine, original, false, citation in [
        ("toAdd_pow", "toAddPow", "to_add_pow", "to_add(power(x, n)), |nat|::mul(to_add(x), n)",
         "to_add(power(x, n)), |nat|::add(to_add(x), n)", "|nat|::mul_comm(n, to_add(x));"),
        ("ofAdd_mul", "ofAddMul", "of_add_mul", "of_add(|nat|::mul(a, b)), power(of_add(a), b)",
         "of_add(|nat|::mul(a, b)), |nat|::pow(of_add(a), b)", "to_add_pow(of_add(a), b);"),
    ]:
        why = (f"cannot prove ensures contract for `{machine}`", "no available equality proves the stated Identity")
        yield Port(f"Nat.{name}", "MathlibNatTypeTags", f"NatTypeTags.{wrapper}", [
            NegativeControl(original, false, why), NegativeControl(citation, "", why),
        ], source_name="type_tags.omg", source_directory="arithmetic/natural/multiplication",
           source_dependencies=("law.omg",), mathlib_module=module, axiom_dependencies=("propext", "Quot.sound"), replay=False)


def superfactorial_ports():
    zero, one, two = "|nat|::Nat::Zero", "one()", "two()"
    succ = "|nat|::Nat::Succ { prev: n }"
    def equation(left, right):
        return f"ensures |proof|::Identity::<|nat|::Nat>({left}, {right})"
    def port(upstream, wrapper, machine, changes, axioms=()):
        why = (f"cannot prove ensures contract for `{machine}`", "no available equality proves the stated Identity")
        return Port(f"Nat.{upstream}", "MathlibSuperFactorial", f"SuperFactorial.{wrapper}",
                    [NegativeControl(old, new, why) for old, new in changes], source_name="superfactorial.omg",
                    source_directory="arithmetic/natural/multiplication", source_dependencies=("law.omg",),
                    mathlib_module="Mathlib.Data.Nat.Factorial.SuperFactorial",
                    inventory_module="Mathlib.Data.Nat.Factorial.SuperFactorial", axiom_dependencies=axioms, replay=False)

    for upstream, wrapper, machine, left, right in [
        ("factorial.eq_1", "factorialZeroEquation", "factorial_zero", f"factorial({zero})", one),
        ("factorial.eq_2", "factorialSuccEquation", "factorial_successor", f"factorial({succ})", f"|nat|::mul({succ}, factorial(n))"),
        ("superFactorial.eq_1", "zeroEquation", "super_factorial_zero", f"super_factorial({zero})", one),
        ("superFactorial.eq_2", "succEquation", "super_factorial_successor", f"super_factorial({succ})",
         f"|nat|::mul(factorial({succ}), super_factorial(n))"),
        ("superFactorial_zero", "atZero", "super_factorial_zero", f"super_factorial({zero})", one),
        ("superFactorial_succ", "atSucc", "super_factorial_successor", f"super_factorial({succ})",
         f"|nat|::mul(factorial({succ}), super_factorial(n))"),
        ("superFactorial_one", "atOne", "super_factorial_one", f"super_factorial({one})", one),
        ("superFactorial_two", "atTwo", "super_factorial_two", f"super_factorial({two})", two),
    ]:
        yield port(upstream, wrapper, machine, [(equation(left, right), equation(left, zero))])

    for upstream, wrapper, machine, left, wrong in [
        ("prod_Icc_factorial", "prodIcc", "prod_icc_factorial", "interval_product(n)", f"interval_product({succ})"),
        ("prod_range_factorial_succ", "prodRangeFactorialSucc", "prod_range_factorial_succ",
         f"range_product(n, {one}, {one})", f"range_product(n, {one}, {zero})"),
        ("prod_range_succ_factorial", "prodRangeSuccFactorial", "prod_range_succ_factorial",
         f"range_product({succ}, {one}, {zero})", f"range_product(n, {one}, {zero})"),
    ]:
        yield port(upstream, wrapper, machine, [
            (equation(left, "super_factorial(n)"), equation(wrong, "super_factorial(n)")),
            (f"{machine}(prev);", ""),
        ], ("propext", "Classical.choice", "Quot.sound"))

    machine = "super_factorial_two_mul"
    actual = equation("super_factorial(|nat|::mul(two(), n))", "even_result(n)")
    yield port("superFactorial_two_mul", "atTwoMul", machine, [
        (actual, equation("super_factorial(n)", "even_result(n)")),
        ("|nat|::pow(odd_product(n), two())", "odd_product(n)"),
        ("super_factorial_two_mul(prev);", ""),
    ], ("propext", "Classical.choice", "Quot.sound"))
    yield port("superFactorial_four_mul", "atFourMul", "super_factorial_four_mul", [
        ("super_factorial(|nat|::mul(four(), n))", "super_factorial(|nat|::mul(two(), n))"),
        ("|nat|::mul(odd_product(|nat|::mul(two(), n)), |nat|::pow(two(), n))", "odd_product(|nat|::mul(two(), n))"),
        ("super_factorial_two_mul(|nat|::mul(two(), n));", ""),
    ], ("propext", "Classical.choice", "Quot.sound"))


def natural_subtraction_port(name, wrapper, left, right, citation=None, axioms=()):
    machine = name.replace("'", "_prime")
    diagnostic = (f"cannot prove ensures contract for `{machine}`",)
    left = left.replace("Nat::", "|nat|::Nat::")
    right = right.replace("Nat::", "|nat|::Nat::")
    equality = f"ensures |proof|::Identity::<|nat|::Nat>({left}, "
    successor = f"|nat|::Nat::Succ {{ prev: {right} }}"
    controls = [NegativeControl(equality + right + ")", equality + successor + ")", diagnostic)]
    if citation:
        controls.append(NegativeControl(citation, "", diagnostic))
    return Port(f"Nat.{name}", "NatSubtraction", wrapper, controls, source_name="subtraction.omg",
                source_directory="arithmetic/natural/multiplication", source_dependencies=("law.omg",),
                axiom_dependencies=axioms, replay=False)


PORTS = (
    Port(
        "OmegaProofs.commonDividesRemainder", "CommonDivisor", "commonDividesRemainder",
        [
            NegativeControl(original, replacement,
                            ("declaration `common_divides_remainder`", "ArgumentTypeMismatch"))
            for original, replacement in (
                ("multiply(m, a, right)", "multiply(m, a, left)"),
                ("multiply(d, b, left)", "left"),
            )
        ],
        source_directory="arithmetic/divisibility", source_name="remainder.omg",
        replay=False, local_reference=True,
    ),
    Port(
        "OmegaProofs.oddSquare", "OddSquare", "oddSquare",
        [
            NegativeControl(
                "|nat|::Nat::Succ { prev: |nat|::mul(modulus(a), a) }",
                "|nat|::mul(modulus(a), a)",
                ("cannot prove ensures contract for `odd_square`",),
            ),
            NegativeControl(
                "|nat|::add_add_add_comm(|nat|::mul(odd(a), a), |nat|::mul(odd(a), a), a, a);",
                "", ("cannot prove ensures contract for `odd_square`",),
            ),
        ],
        source_directory="arithmetic/natural/multiplication", source_name="odd_square.omg",
        source_dependencies=("law.omg",), axiom_dependencies=("propext",), replay=False,
        local_reference=True,
    ),
    Port(
        "Nat.zero_add", "NatAddLaws", "natZeroAdd",
        [
            NegativeControl(
                "add(Nat::Zero, b), b)", "add(Nat::Zero, b), Nat::Succ { prev: b })",
                ("cannot prove ensures contract for `zero_add`", "no available equality"),
            ),
            NegativeControl(
                "zero_add(prev);", "",
                ("cannot prove ensures contract for `zero_add`", "no available equality"),
            ),
        ],
        source_directory="arithmetic/natural/multiplication",
        replay=False,
    ),
    Port(
        "Nat.succ_add", "NatAddLaws", "natSuccAdd",
        [
            NegativeControl(
                "add(Nat::Succ { prev: a }, b), Nat::Succ { prev: add(a, b) })", "add(Nat::Succ { prev: a }, b), add(a, b))",
                ("cannot prove ensures contract for `succ_add`", "no available equality"),
            ),
            NegativeControl(
                "succ_add(a, prev);", "",
                ("cannot prove ensures contract for `succ_add`", "no available equality"),
            ),
        ],
        source_directory="arithmetic/natural/multiplication",
        replay=False,
    ),
    Port(
        "Nat.add_assoc", "NatAddLaws", "natAddAssoc",
        [
            NegativeControl(
                "add(add(a, b), c), add(a, add(b, c)))", "add(add(a, b), c), add(a, b))",
                ("cannot prove ensures contract for `add_assoc`", "no available equality"),
            ),
            NegativeControl(
                "add_assoc(a, b, prev);", "",
                ("cannot prove ensures contract for `add_assoc`", "no available equality"),
            ),
        ],
        source_directory="arithmetic/natural/multiplication",
        replay=False,
    ),
    Port(
        "Nat.add_left_comm", "NatAddLaws", "natAddLeftComm",
        [
            NegativeControl(
                "add(a, add(b, c)), add(b, add(a, c)))", "add(a, add(b, c)), add(b, c))",
                ("cannot prove ensures contract for `add_left_comm`", "no available equality"),
            ),
            NegativeControl(
                "add_comm(a, b);", "",
                ("cannot prove ensures contract for `add_left_comm`", "no available equality"),
            ),
        ],
        source_directory="arithmetic/natural/multiplication",
        replay=False,
    ),
    Port(
        "Nat.add_right_comm", "NatAddLaws", "natAddRightComm",
        [
            NegativeControl(
                "add(add(a, b), c), add(add(a, c), b))", "add(add(a, b), c), add(a, c))",
                ("cannot prove ensures contract for `add_right_comm`", "no available equality"),
            ),
            NegativeControl(
                "add_comm(b, c);", "",
                ("cannot prove ensures contract for `add_right_comm`", "no available equality"),
            ),
        ],
        source_directory="arithmetic/natural/multiplication",
        replay=False,
    ),
    Port(
        "Nat.add_add_add_comm", "NatAddLaws", "natAddAddAddComm",
        [
            NegativeControl(
                "add(add(a, b), add(c, d)), add(add(a, c), add(b, d)))", "add(add(a, b), add(c, d)), add(add(a, c), d))",
                ("cannot prove ensures contract for `add_add_add_comm`", "no available equality"),
            ),
            NegativeControl(
                "add_left_comm(b, c, d);", "",
                ("cannot prove ensures contract for `add_add_add_comm`", "no available equality"),
            ),
        ],
        source_directory="arithmetic/natural/multiplication",
        replay=False,
    ),
    Port(
        "Nat.mul_add", "NatMultiplication", "natMulAdd",
        [
            NegativeControl("add(mul(a, b), mul(a, c))", "add(mul(a, b), c)", (
                "cannot prove ensures contract for `mul_add` in the case `Nat::Succ`",
                "cannot prove ensures contract for `mul_assoc` in the case `Nat::Succ`",
            )),
            NegativeControl("mul_add(a, b, prev);", "", (
                "cannot prove ensures contract for `mul_add` in the case `Nat::Succ`",
            )),
            NegativeControl("add_assoc(mul(a, b), mul(a, prev), a);", "", (
                "cannot prove ensures contract for `mul_add` in the case `Nat::Succ`",
            )),
        ],
        source_directory="arithmetic/natural/multiplication",
        replay=False,
    ),
    Port(
        "Nat.mul_assoc", "NatMultiplication", "natMulAssoc",
        [
            NegativeControl("mul(mul(a, b), c), mul(a, mul(b, c))", "mul(mul(a, b), c), mul(a, b)", (
                "cannot prove ensures contract for `mul_assoc` in the case `Nat::Zero`",
            )),
            NegativeControl("mul_assoc(a, b, prev);", "", (
                "cannot prove ensures contract for `mul_assoc` in the case `Nat::Succ`",
            )),
            NegativeControl("mul_add(a, mul(b, prev), b);", "", (
                "cannot prove ensures contract for `mul_assoc` in the case `Nat::Succ`",
            )),
        ],
        source_directory="arithmetic/natural/multiplication",
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "Nat.mul_zero", "NatMultiplication", "natMulZero",
        [
            NegativeControl("mul(a, Nat::Zero), Nat::Zero", "mul(a, Nat::Zero), a", (
                "cannot prove ensures contract for `mul_zero`",
            )),
        ],
        source_directory="arithmetic/natural/multiplication", replay=False,
    ),
    Port(
        "Nat.mul_succ", "NatMultiplication", "natMulSucc",
        [
            NegativeControl("add(mul(a, b), a))", "add(mul(a, b), b))", (
                "cannot prove ensures contract for `mul_succ`",
            )),
        ],
        source_directory="arithmetic/natural/multiplication", replay=False,
    ),
    Port(
        "Nat.zero_mul", "NatMultiplication", "natZeroMul",
        [
            NegativeControl("mul(Nat::Zero, b), Nat::Zero", "mul(Nat::Zero, b), b", (
                "cannot prove ensures contract for `zero_mul` in the case `Nat::Succ`",
            )),
            NegativeControl("zero_mul(prev);", "", (
                "cannot prove ensures contract for `zero_mul` in the case `Nat::Succ`",
            )),
        ],
        source_directory="arithmetic/natural/multiplication", replay=False,
    ),
    Port(
        "Nat.one_mul", "NatMultiplication", "natOneMul",
        [
            NegativeControl("mul(Nat::Succ { prev: Nat::Zero }, b), b", "mul(Nat::Succ { prev: Nat::Zero }, b), Nat::Zero", (
                "cannot prove ensures contract for `one_mul` in the case `Nat::Succ`",
            )),
            NegativeControl("one_mul(prev);", "", (
                "cannot prove ensures contract for `one_mul` in the case `Nat::Succ`",
            )),
        ],
        source_directory="arithmetic/natural/multiplication", replay=False,
    ),
    Port(
        "Nat.mul_one", "NatMultiplication", "natMulOne",
        [
            NegativeControl("mul(a, Nat::Succ { prev: Nat::Zero }), a", "mul(a, Nat::Succ { prev: Nat::Zero }), Nat::Zero", (
                "cannot prove ensures contract for `mul_one` in the case `Nat::Succ`",
            )),
            NegativeControl("mul_one(prev);", "", (
                "cannot prove ensures contract for `mul_one` in the case `Nat::Succ`",
            )),
        ],
        source_directory="arithmetic/natural/multiplication", replay=False,
    ),
    Port(
        "Nat.mul_two", "NatMultiplication", "natMulTwo",
        [
            NegativeControl("mul(a, Nat::Succ { prev: Nat::Succ { prev: Nat::Zero } }), add(a, a))",
                            "mul(a, Nat::Succ { prev: Nat::Succ { prev: Nat::Zero } }), a)", (
                "cannot prove ensures contract for `mul_two`",
            )),
            NegativeControl("mul_one(a);", "", (
                "cannot prove ensures contract for `mul_two`",
            )),
        ],
        source_directory="arithmetic/natural/multiplication", replay=False,
    ),
    natural_product_port(
        "succ_mul", "natSuccMul",
        "mul(Nat::Succ { prev: a }, b), add(mul(a, b), b)",
        "mul(Nat::Succ { prev: a }, b), add(mul(a, b), a)", "succ_mul(a, prev);",
    ),
    natural_product_port(
        "mul_comm", "natMulComm",
        "mul(a, b), mul(b, a))",
        "mul(a, b), mul(b, b))", "succ_mul(prev, a);",
    ),
    natural_product_port(
        "add_mul", "natAddMul",
        "mul(add(a, b), c), add(mul(a, c), mul(b, c))",
        "mul(add(a, b), c), add(mul(a, c), mul(b, b))", "mul_add(c, a, b);", axioms=("propext",),
    ),
    natural_product_port(
        "two_mul", "natTwoMul",
        "Nat::Zero } }, a), add(a, a))",
        "Nat::Zero } }, a), a)", "one_mul(a);",
    ),
    natural_product_port(
        "mul_left_comm", "natMulLeftComm",
        "mul(a, mul(b, c)), mul(b, mul(a, c))",
        "mul(a, mul(b, c)), mul(b, mul(b, c))", "mul_comm(a, b);", axioms=("propext",),
    ),
    natural_product_port(
        "mul_right_comm", "natMulRightComm",
        "mul(mul(a, b), c), mul(mul(a, c), b)",
        "mul(mul(a, b), c), mul(mul(a, c), a)", "mul_comm(b, c);", axioms=("propext",),
    ),
    natural_product_port(
        "mul_mul_mul_comm", "natMulMulMulComm",
        "mul(mul(a, b), mul(c, d)), mul(mul(a, c), mul(b, d))",
        "mul(mul(a, b), mul(c, d)), mul(mul(a, c), mul(b, c))", "mul_left_comm(b, c, d);", axioms=("propext",),
    ),
    natural_power_port(
        "pow_zero", "natPowZero",
        ("pow(x, Nat::Zero)", "Nat::Succ { prev: Nat::Zero }"),
    ),
    natural_power_port(
        "pow_succ", "natPowSucc",
        ("pow(x, Nat::Succ { prev: n })", "mul(pow(x, n), x)"),
    ),
    natural_power_port(
        "pow_add_one", "natPowAddOne",
        ("pow(x, add(n, Nat::Succ { prev: Nat::Zero }))", "mul(pow(x, n), x)"),
    ),
    natural_power_port(
        "pow_one", "natPowOne",
        ("pow(x, Nat::Succ { prev: Nat::Zero })", "x"), "one_mul(x);", axioms=("propext",),
    ),
    natural_power_port(
        "pow_succ'", "natPowSuccPrime",
        ("pow(x, Nat::Succ { prev: n })", "mul(x, pow(x, n))"), "mul_comm(pow(x, n), x);",
    ),
    natural_power_port(
        "pow_add_one'", "natPowAddOnePrime",
        ("pow(x, add(n, Nat::Succ { prev: Nat::Zero }))", "mul(x, pow(x, n))"), "pow_succ_prime(x, n);",
    ),
    natural_power_port(
        "one_pow", "natOnePow",
        ("pow(Nat::Succ { prev: Nat::Zero }, n)", "Nat::Succ { prev: Nat::Zero }"), "one_pow(prev);",
    ),
    natural_power_port(
        "pow_two", "natPowTwo",
        ("pow(x, Nat::Succ { prev: Nat::Succ { prev: Nat::Zero } })", "mul(x, x)"), "pow_one(x);", axioms=("propext",),
    ),
    natural_power_port(
        "pow_add", "natPowAdd",
        ("pow(x, add(m, n))", "mul(pow(x, m), pow(x, n))"), "pow_add(x, m, prev);", axioms=("propext",),
    ),
    natural_power_port(
        "pow_add'", "natPowAddPrime",
        ("pow(x, add(m, n))", "mul(pow(x, n), pow(x, m))"), "mul_comm(pow(x, m), pow(x, n));", axioms=("propext",),
    ),
    natural_power_port(
        "pow_mul", "natPowMul",
        ("pow(x, mul(m, n))", "pow(pow(x, m), n)"), "pow_mul(x, m, prev);", axioms=("propext",),
    ),
    natural_power_port(
        "pow_mul'", "natPowMulPrime",
        ("pow(x, mul(m, n))", "pow(pow(x, n), m)"), "pow_mul(x, n, m);", axioms=("propext",),
    ),
    natural_power_port(
        "mul_pow", "natMulPow",
        ("pow(mul(x, y), n)", "mul(pow(x, n), pow(y, n))"), "mul_pow(x, y, prev);", axioms=("propext",),
    ),
    *natural_add_cancellation_ports(),
    *superfactorial_ports(),
    *natural_equivalence_ports(),
    *nonzero_natural_cast_ports(),
    *natural_type_tag_ports(),
    natural_subtraction_port(
        "pred_zero", "natPredZero", "pred(Nat::Zero)", "Nat::Zero",
    ),
    natural_subtraction_port(
        "pred_succ", "natPredSucc", "pred(Nat::Succ { prev: n })", "n",
    ),
    natural_subtraction_port(
        "sub_zero", "natSubZero", "sub(n, Nat::Zero)", "n",
    ),
    natural_subtraction_port(
        "sub_succ", "natSubSucc", "sub(n, Nat::Succ { prev: m })", "pred(sub(n, m))",
    ),
    natural_subtraction_port(
        "sub_one", "natSubOne", "sub(n, Nat::Succ { prev: Nat::Zero })", "pred(n)",
    ),
    natural_subtraction_port(
        "pred_eq_sub_one", "natPredEqSubOne", "pred(n)", "sub(n, Nat::Succ { prev: Nat::Zero })",
    ),
    natural_subtraction_port(
        "zero_sub_one", "natZeroSubOne",
        "sub(Nat::Zero, Nat::Succ { prev: Nat::Zero })", "Nat::Zero",
    ),
    natural_subtraction_port(
        "add_one_sub_one", "natAddOneSubOne",
        "sub(|nat|::add(n, Nat::Succ { prev: Nat::Zero }), Nat::Succ { prev: Nat::Zero })", "n",
    ),
    natural_subtraction_port(
        "succ_sub_succ", "natSuccSubSucc",
        "sub(Nat::Succ { prev: n }, Nat::Succ { prev: m })", "sub(n, m)",
        "succ_sub_succ(n, prev);",
    ),
    natural_subtraction_port(
        "zero_sub", "natZeroSub", "sub(Nat::Zero, n)", "Nat::Zero",
        "zero_sub(prev);",
    ),
    natural_subtraction_port(
        "sub_self", "natSubSelf", "sub(n, n)", "Nat::Zero",
        "sub_self(prev);",
    ),
    natural_subtraction_port(
        "sub_add_eq", "natSubAddEq",
        "sub(a, |nat|::add(b, c))", "sub(sub(a, b), c)",
        "sub_add_eq(a, b, prev);", axioms=("propext",),
    ),
    natural_subtraction_port(
        "sub_sub", "natSubSub",
        "sub(sub(n, m), k)", "sub(n, |nat|::add(m, k))",
        "sub_add_eq(n, m, k);", axioms=("propext",),
    ),
    natural_subtraction_port(
        "add_sub_cancel", "natAddSubCancel",
        "sub(|nat|::add(n, m), m)", "n",
        "add_sub_cancel(n, prev);", axioms=("propext",),
    ),
    natural_subtraction_port(
        "add_sub_cancel_right", "natAddSubCancelRight",
        "sub(|nat|::add(a, b), b)", "a",
        "add_sub_cancel(a, b);", axioms=("propext",),
    ),
    natural_subtraction_port(
        "add_sub_cancel_left", "natAddSubCancelLeft",
        "sub(|nat|::add(n, m), n)", "m",
        "add_sub_cancel_left(prev, m);", axioms=("propext",),
    ),
    natural_subtraction_port(
        "sub_succ'", "natSubSuccPrime",
        "sub(m, Nat::Succ { prev: n })", "sub(sub(m, n), Nat::Succ { prev: Nat::Zero })",
    ),
    Port(
        "Nat.add_comm", "NatAddComm", "natAddComm",
        [
            NegativeControl("add(a, b), add(b, a)", "add(a, b), b", (
                "cannot prove ensures contract for `add_comm` in the case `Nat::Zero`",
            )),
            NegativeControl("add_comm(a, prev);", "", (
                "cannot prove ensures contract for `add_comm` in the case `Nat::Succ`",
            )),
            NegativeControl("succ_add(prev, a);", "", (
                "cannot prove ensures contract for `add_comm` in the case `Nat::Succ`",
            )),
        ],
        source_directory="arithmetic/natural/add_comm",
        replay=False,
    ),
)
