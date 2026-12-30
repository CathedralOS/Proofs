"""Reference bindings and negative controls for fixed width."""
from dataclasses import replace
from pathlib import Path
from ..compiled import compiled_statement
from ..model import NegativeControl, Port


INTEGER_WIDTHS = (8, 16, 32, 64)


def fixed_width_comparison_ports():
    # Each row gives the whole comparison contract and a false conclusion.
    shapes = (
        ("le_refl", "x", (), "x <= x", "x < x"),
        ("le_rfl", "x", (), "x <= x", "x < x"),
        ("lt_irrefl", "x", (), "!(x < x)", "x < x"),
        ("le_of_eq", "xy", ("x == y",), "x <= y", "x < y"),
        ("le_of_lt", "xy", ("x < y",), "x <= y", "y <= x"),
        ("ne_of_lt", "xy", ("x < y",), "x != y", "x == y"),
        ("lt_asymm", "xy", ("x < y",), "!(y < x)", "y < x"),
        ("le_antisymm", "xy", ("x <= y", "y <= x"), "x == y", "x != y"),
        ("lt_of_le_of_lt", "xyz", ("x <= y", "y < z"), "x < z", "z < x"),
        ("lt_of_lt_of_le", "xyz", ("x < y", "y <= z"), "x < z", "z < x"),
        ("lt_of_le_of_ne", "xy", ("x <= y", "x != y"), "x < y", "y < x"),
        ("le_total", "xy", (), "x <= y || y <= x", "x < y || y < x"),
        ("lt_or_lt_of_ne", "xy", ("x != y",), "x < y || y < x", "x < y || x == y"),
        ("lt_or_le", "xy", (), "x < y || y <= x", "x < y || y < x"),
        ("le_or_lt", "xy", (), "x <= y || y < x", "x < y || y < x"),
        ("lt_or_eq_of_le", "xy", ("x <= y",), "x < y || x == y", "x < y || y < x"),
    )
    def lean_relation(clause):
        if clause.startswith("!(") and clause.endswith(")"):
            return "¬" + lean_relation(clause[2:-1])
        for omega, lean in ((" <= ", " ≤ "), (" == ", " = "), (" != ", " ≠ "), (" || ", " ∨ ")):
            clause = clause.replace(omega, lean)
        return clause

    for prefix, primitive in (("UInt", "u"), ("Int", "i")):
        for width in INTEGER_WIDTHS:
            scalar = f"{primitive}{width}"
            carrier = f"{prefix}{width}"
            constant = f"{carrier}.zero_lt_one"
            constant_header = "public machine zero_lt_one()\nensures "
            yield Port(constant, "FixedWidthOrder", constant, [
                NegativeControl(constant_header + f"0{scalar} < 1{scalar}", constant_header + f"1{scalar} < 0{scalar}",
                                ("cannot prove ensures contract for exit from zero_lt_one",)),
            ], source_directory="arithmetic/fixed_width/order", source_name=f"{scalar}.omg",
                axiom_dependencies=("propext",), lean_type="0 < 1", replay=False)
            for name, variables, premises, goal, false_goal in shapes:
                parameters = ", ".join(f"{var}: {scalar}" for var in variables)
                def header(requirements, ensures):
                    return "\n".join([f"public machine {name}({parameters})",
                                      *(f"requires {req}" for req in requirements), f"ensures {ensures}\n{{"])
                original = header(premises, goal)
                failure = (f"cannot prove ensures contract for exit from {name} at statement",)
                controls = [NegativeControl(original, header(premises, false_goal), failure)]
                for i in range(len(premises)):
                    controls.append(NegativeControl(original, header(premises[:i] + premises[i + 1:], goal), failure))
                if name in ("lt_of_le_of_lt", "lt_of_lt_of_le", "ne_of_lt"):
                    weak = [premise.replace(" < ", " <= ") for premise in premises]
                    controls.append(NegativeControl(original, header(weak, goal), failure))
                if name == "le_total":
                    split = original + "\n    transition { x <= y -> {}, _ -> {} }"
                    controls.append(NegativeControl(split, original, failure))
                axioms = ("propext",)
                if prefix == "UInt" and name == "le_antisymm":
                    axioms = ()
                elif name in ("lt_or_le", "le_or_lt") or (
                    prefix == "Int" and name in ("ne_of_lt", "le_antisymm", "lt_of_le_of_ne", "lt_or_lt_of_ne")
                ):
                    axioms = ("propext", "Quot.sound")
                elif prefix == "Int" and name == "lt_or_eq_of_le":
                    axioms = ("propext", "Classical.choice", "Quot.sound")
                declaration = f"{carrier}.{name}"
                binders = " ".join(variables) + f" : {carrier}"
                binders = f"({binders})" if name in ("le_refl", "le_total", "lt_or_le", "le_or_lt") else f"{{{binders}}}"
                lean_type = f"∀ {binders}, " + " → ".join(lean_relation(clause) for clause in (*premises, goal))
                yield Port(declaration, "FixedWidthOrder", declaration, controls, source_directory="arithmetic/fixed_width/order",
                           source_name=f"{scalar}.omg", axiom_dependencies=axioms, lean_type=lean_type, replay=False)


def fixed_width_order_equivalences():
    # Each false conclusion tests an endpoint or direction of the equivalence.
    shapes = (
        ("not_le", "(!(x <= y)) == (y < x)",
         "(!(x <= y)) == (y <= x)", "(!(x <= y)) == (x < y)", "¬x ≤ y ↔ y < x"),
        ("not_lt", "(!(x < y)) == (y <= x)",
         "(!(x < y)) == (y < x)", "(!(x < y)) == (x <= y)", "¬x < y ↔ y ≤ x"),
        ("lt_iff_le_and_ne", "(x < y) == (x <= y && x != y)",
         "(x <= y) == (x <= y && x != y)", "(x < y) == (x <= y && x == y)",
         "x < y ↔ x ≤ y ∧ x ≠ y"),
        ("le_iff_lt_or_eq", "(x <= y) == (x < y || x == y)",
         "(x < y) == (x < y || x == y)", "(x <= y) == (y < x || x == y)",
         "x ≤ y ↔ x < y ∨ x = y"),
        ("le_antisymm_iff", "(x == y) == (x <= y && y <= x)",
         "(x != y) == (x <= y && y <= x)", "(x == y) == (x <= y && x <= y)",
         "x = y ↔ x ≤ y ∧ y ≤ x"),
    )
    for prefix, primitive in (("UInt", "u"), ("Int", "i")):
        for width in INTEGER_WIDTHS:
            carrier, scalar = f"{prefix}{width}", f"{primitive}{width}"
            for name, goal, false_left, false_right, statement in shapes:
                declaration = f"{carrier}.{name}"
                header = f"public machine {name}(x: {scalar}, y: {scalar})\nensures "
                diagnostic = (f"cannot prove ensures contract for exit from {name}",)
                controls = [NegativeControl(header + goal, header + wrong, diagnostic)
                            for wrong in (false_left, false_right)]
                if name == "not_le":
                    axioms = ("propext",)
                elif prefix == "UInt":
                    axioms = () if name == "le_antisymm_iff" else ("propext",)
                elif name in ("le_iff_lt_or_eq", "not_lt"):
                    axioms = ("propext", "Classical.choice", "Quot.sound")
                else:
                    axioms = ("propext", "Quot.sound")
                yield Port(declaration, "FixedWidthOrder", declaration, controls,
                           source_directory="arithmetic/fixed_width/order", source_name=f"{scalar}.omg",
                           axiom_dependencies=axioms, lean_type=f"∀ {{x y : {carrier}}}, {statement}",
                           replay=False)


def fixed_width_min_max_ports():
    for width in INTEGER_WIDTHS:
        for carrier, scalar in ((f"Int{width}", f"i{width}"), (f"UInt{width}", f"u{width}")):
            for operation, left, right in (("min", "a", "b"), ("max", "b", "a")):
                name = f"{operation}_def"
                header = f"public machine {name}(a: {scalar}, b: {scalar}) -> {scalar}\n"
                def contract(on_le, otherwise):
                    return header + f"ensures (!(a <= b) || result == {on_le}), ((a <= b) || result == {otherwise})"
                refusal = (f"cannot prove ensures contract for exit from {name}",)
                controls = [NegativeControl(contract(left, right), wrong, refusal)
                            for wrong in (contract(right, right), contract(left, left))]
                declaration = f"{carrier}.{name}"
                yield Port(declaration, "FixedWidthMinMax", declaration, controls,
                           source_directory="arithmetic/fixed_width/min_max", source_name=f"{scalar}.omg",
                           lean_type=f"∀ {{a b : {carrier}}}, {operation} a b = if a ≤ b then {left} else {right}",
                           replay=False, run_source=operation == "min" and scalar in ("i8", "u64"))


def fixed_width_mask_order_ports():
    for width in INTEGER_WIDTHS:
        carrier, scalar = f"UInt{width}", f"u{width}"
        both = f"x0: {scalar}, x1: {scalar}"
        for name, parameters, lean_statement, requirement, goal, false_goal in (
            ("and_le_left", both, f"∀ (x y : {carrier}), x &&& y ≤ x",
             "", "((x0 & x1) <= x0)", "((x0 & x1) < x0)"),
            ("and_le_right", both, f"∀ (x y : {carrier}), x &&& y ≤ y",
             "", "((x0 & x1) <= x1)", "((x0 & x1) < x1)"),
            ("left_le_or", both, f"∀ (x y : {carrier}), x ≤ x ||| y",
             "", "(x0 <= (x0 | x1))", "(x0 < (x0 | x1))"),
            ("right_le_or", both, f"∀ (x y : {carrier}), y ≤ x ||| y",
             "", "(x1 <= (x0 | x1))", "(x1 < (x0 | x1))"),
            ("lt_add_one", f"x0: {scalar}", f"∀ (x : {carrier}), x ≠ -1 → x < x + 1",
             f"requires (x0 != (0{scalar} -% 1{scalar}))\n",
             f"(x0 < (x0 +% 1{scalar}))", f"((x0 +% 1{scalar}) < x0)"),
            ("and_lt_add_one", both, f"∀ (x y : {carrier}), y ≠ -1 → x &&& y < y + 1",
             f"requires (x1 != (0{scalar} -% 1{scalar}))\n",
             f"((x0 & x1) < (x1 +% 1{scalar}))", "((x0 & x1) < x1)"),
        ):
            header = f"public machine {name}({parameters})\n"
            original = header + requirement + "ensures " + goal
            controls = [NegativeControl(original, header + requirement + "ensures " + false_goal,
                                        (f"cannot prove ensures contract for exit from {name}",))]
            if requirement:
                helper = "below_max" if name == "lt_add_one" else "lt_add_one"
                controls.append(NegativeControl(original, header + "ensures " + goal,
                                                (f"cannot prove requires contract for call {helper} from {name}",)))
            declaration = f"{carrier}.{name}"
            replay = width in (8, 64) and name in ("and_le_left", "left_le_or")
            yield Port(declaration, "FixedWidthMaskOrder", declaration, controls,
                       source_directory="arithmetic/fixed_width/mask_order", source_name=f"{scalar}.omg",
                       axiom_dependencies=("propext", "Quot.sound"), lean_type=lean_statement, replay=replay,
                       saved_caller=f"{scalar}_{name}_caller.omg" if replay else "main.omg")


def fixed_width_ring_ports():
    # The signed and unsigned declarations can use different axioms for the same law.
    common = (
        (("propext",), "add_assoc add_comm add_mul add_sub_cancel add_zero mul_add mul_assoc "
         "mul_one mul_succ mul_two mul_zero one_mul sub_add_cancel sub_eq_add_neg sub_self "
         "sub_zero succ_mul two_mul zero_add zero_mul"),
        (("propext", "Quot.sound"), "add_neg_eq_sub mul_neg mul_sub neg_add neg_eq_neg_one_mul "
         "neg_mul neg_mul_comm neg_mul_neg neg_neg neg_sub sub_mul sub_neg"),
        (("propext", "Classical.choice", "Quot.sound"), "add_left_neg add_right_neg"),
        ((), "neg_zero"),
    )
    signed = (((), "mul_comm zero_sub"), (("propext", "Quot.sound"), "sub_sub"))
    unsigned = ((("propext",), "mul_comm zero_sub"), ((), "neg_one_eq"),
                (("propext", "Quot.sound"), "sub_eq_add_mul"))
    yield from fixed_width_equation_ports("arithmetic/fixed_width/ring", common, signed, unsigned)


def fixed_width_bitwise_ports():
    quot = ("propext", "Quot.sound")
    choice = ("propext", "Classical.choice", "Quot.sound")
    common = (
        (quot, "and_assoc and_comm and_self and_zero not_neg_one not_zero or_assoc or_comm "
         "or_self or_zero xor_assoc xor_comm xor_self xor_zero zero_and zero_or zero_xor"),
        (choice, "and_neg_one and_not_self neg_add_mul_eq_mul_not neg_eq_not_add "
         "neg_mul_not_eq_add_mul neg_one_and neg_one_or neg_one_xor not_and_self "
         "not_eq_neg_sub not_not not_or_self not_xor or_neg_one or_not_self xor_neg_one xor_not"),
    )
    for port in fixed_width_equation_ports("arithmetic/fixed_width/bitwise", common, ((choice, "not_eq_neg_add"),), ()):
        scalar = Path(port.source_name).stem
        if scalar in ("i8", "u16") and port.lean_theorem in ("and_comm", "or_comm", "xor_self"):
            port = replace(port, replay=True, saved_caller=f"{scalar}_{port.lean_theorem}_caller.omg")
        yield port
    yield from fixed_width_implication_ports("arithmetic/fixed_width/bitwise", (
        (choice, "not_eq_comm not_inj"),
        (quot, "xor_eq_zero_iff xor_left_inj xor_right_inj"),
    ))


def fixed_width_bitwise_extrema_ports():
    for width in INTEGER_WIDTHS:
        for carrier, scalar in ((f"Int{width}", f"i{width}"), (f"UInt{width}", f"u{width}")):
            for theorem, form, axioms in (
                ("and_eq_neg_one_iff", "equivalence", ("propext", "Classical.choice", "Quot.sound")),
                ("or_eq_zero_iff", "equivalence", ("propext", "Quot.sound")),
                ("not_ne_self", "disequality", ("propext", "Classical.choice", "Quot.sound")),
                ("ne_not_self", "disequality", ("propext", "Classical.choice", "Quot.sound")),
                ("zero_ne_one", "disequality", ("propext",)),
            ):
                yield Port(f"{carrier}.{theorem}", "FixedWidthEquations", theorem, [], replay=False,
                           source_directory="arithmetic/fixed_width/bitwise", source_name=f"{scalar}_extrema.omg",
                           source_dependencies=(f"{scalar}.omg",), axiom_dependencies=axioms,
                           compiled_integer_form=form)


def fixed_width_equation_ports(directory, common, signed, unsigned):
    for width in INTEGER_WIDTHS:
        for carrier, scalar, extra in ((f"Int{width}", f"i{width}", signed),
                                      (f"UInt{width}", f"u{width}", unsigned)):
            for axioms, names in (*common, *extra):
                for name in names.split():
                    yield Port(f"{carrier}.{name}", "FixedWidthEquations", name, [], replay=False,
                               source_directory=directory, source_name=f"{scalar}.omg",
                               axiom_dependencies=axioms, compiled_integer_form="equation")


def fixed_width_cancellation_ports():
    laws = (
        (("propext",), "add_eq_left add_eq_right add_left_inj add_right_inj eq_sub_iff_add_eq "
         "left_eq_add right_eq_add sub_eq_iff_eq_add sub_left_inj"),
        (("propext", "Quot.sound"), "neg_inj neg_ne_zero sub_right_inj"),
    )
    yield from fixed_width_implication_ports("arithmetic/fixed_width/ring", laws)


def fixed_width_implication_ports(directory, laws):
    for width in INTEGER_WIDTHS:
        for carrier, scalar in ((f"Int{width}", f"i{width}"), (f"UInt{width}", f"u{width}")):
            for axioms, names in laws:
                for name in names.split():
                    yield Port(f"{carrier}.{name}", "FixedWidthEquations", name, [], replay=False,
                               source_directory=directory, source_name=f"{scalar}_cancellation.omg",
                               source_dependencies=(f"{scalar}.omg",), axiom_dependencies=axioms,
                               compiled_integer_form="equivalence")


def check_integer_statement(port, report, source):
    row = compiled_statement(port, report)
    scalar = row["scalar"]
    if row["form"] != port.compiled_integer_form:
        raise RuntimeError(f"Lean statement has unexpected form for {port.name}")
    if port.compiled_integer_form == "equivalence":
        return check_cancellation_directions(port, row, source)
    if port.compiled_integer_form == "disequality":
        parameters = ", ".join(f"x{i}: {scalar}" for i in range(row["arity"]))
        prefix = f"public machine {port.lean_theorem}({parameters})\nensures "
        header = prefix + row["left"]
        if source.count(header + "\n{") != 1:
            raise RuntimeError(f"Omega disequality differs from Lean for {port.name}")
        return [NegativeControl(header, prefix + "!" + row["left"],
                                (f"cannot prove ensures contract for exit from {port.lean_theorem}",))]
    if port.source_name != f"{scalar}.omg":
        raise RuntimeError(f"Omega carrier differs from Lean for {port.name}")
    parameters = ", ".join(f"x{i}: {scalar}" for i in range(row["arity"]))
    prefix = f"public machine {port.lean_theorem}({parameters})\nensures {row['left']} == "
    header = prefix + row["right"]
    if source.count(header + "\n{}") != 1:
        raise RuntimeError(f"Omega modular equation differs from Lean for {port.name}")
    return [NegativeControl(header, prefix + f"({row['right']} +% 1{scalar})",
                            (f"cannot prove ensures contract for exit from {port.lean_theorem} at statement",))]


def check_cancellation_directions(port, row, source):
    scalar = row["scalar"]
    parameters = ", ".join(f"x{i}: {scalar}" for i in range(row["arity"]))
    left, right = row["left"], row["right"]
    reverse = ("backward", right, left)
    if port.lean_theorem == "neg_ne_zero":
        # Lean checks the contrapositive bridge for these decidable equalities.
        if left.count(" != ") != 1 or right.count(" != ") != 1:
            raise RuntimeError(f"Expected two disequalities for {port.name}")
        reverse = ("backward_contrapositive", left.replace(" != ", " == "), right.replace(" != ", " == "))
    controls = []
    for direction, premise, conclusion in (("forward", left, right), reverse):
        name = f"{port.lean_theorem}_{direction}"
        prefix = f"public machine {name}({parameters})\nrequires {premise}\nensures "
        header = prefix + conclusion
        if source.count(header + "\n{") != 1:
            raise RuntimeError(f"Omega {direction} implication differs from Lean for {port.name}")
        controls.append(NegativeControl(header, prefix + f"!{conclusion}",
                                        (f"cannot prove ensures contract for exit from {name} at statement",)))
    return controls


def fixed_width_bound_ports():
    # The Lean file checks each signed minimum and maximum against its decimal literal.
    for width in INTEGER_WIDTHS:
        low = -(1 << (width - 1))
        high = (1 << (width - 1)) - 1
        carrier = f"Int{width}"
        minimum, maximum = f"{carrier}.minValue", f"{carrier}.maxValue"
        signed = (
            ("minValue_le", f"{minimum} ≤ a", f"{low} <= a", (f"{low} < a",)),
            ("le_maxValue", f"a ≤ {maximum}", f"a <= {high}", (f"a < {high}",)),
            ("not_lt_minValue", f"¬a < {minimum}", f"!(a < {low})", (f"!(a <= {low})",)),
            ("not_maxValue_lt", f"¬{maximum} < a", f"!({high} < a)", (f"!({high} <= a)",)),
            ("le_minValue_iff", f"a ≤ {minimum} ↔ a = {minimum}",
             f"(a <= {low}) == (a == {low})",
             (f"(a < {low}) == (a == {low})", f"(a <= {low}) == (a != {low})")),
            ("maxValue_le_iff", f"{maximum} ≤ a ↔ a = {maximum}",
             f"({high} <= a) == (a == {high})",
             (f"({high} < a) == (a == {high})", f"({high} <= a) == (a != {high})")),
        )
        unsigned = (
            ("zero_le", "0 ≤ a", "0 <= a", ("0 < a",)),
            ("not_lt_zero", "¬a < 0", "!(a < 0)", ("!(a <= 0)",)),
            ("lt_one_iff", "a < 1 ↔ a = 0", "(a < 1) == (a == 0)",
             ("(a <= 1) == (a == 0)", "(a < 1) == (a != 0)")),
            ("le_zero_iff", "a ≤ 0 ↔ a = 0", "(a <= 0) == (a == 0)",
             ("(a < 0) == (a == 0)", "(a <= 0) == (a != 0)")),
            ("pos_iff_ne_zero", "0 < a ↔ a ≠ 0", "(0 < a) == (a != 0)",
             ("(0 <= a) == (a != 0)", "(0 < a) == (a == 0)")),
        )
        for owner, scalar, laws in ((carrier, f"i{width}", signed), (f"UInt{width}", f"u{width}", unsigned)):
            for name, proposition, conclusion, false_conclusions in laws:
                binder = f"(a : {owner})" if name in ("le_maxValue", "minValue_le") else f"{{a : {owner}}}"
                header = f"public machine {name}(a: {scalar})\nensures "
                diagnostic = (f"cannot prove ensures contract for exit from {name}",)
                controls = [NegativeControl(header + conclusion, header + wrong, diagnostic)
                            for wrong in false_conclusions]
                axioms = ("propext", "Classical.choice", "Quot.sound") if owner == carrier else ("propext",)
                if name == "lt_one_iff":
                    axioms = ("propext", "Quot.sound")
                declaration = f"{owner}.{name}"
                yield Port(declaration, "FixedWidthBounds", declaration, controls, source_name=f"{scalar}.omg",
                           source_directory="arithmetic/fixed_width/bounds", lean_type=f"∀ {binder}, {proposition}",
                           axiom_dependencies=axioms, replay=False)


def integer_order_ports(theorem, relation, suffix):
    conclusion = f"ensures x {relation} z"
    reversed_goal = f"ensures z {relation} x"
    left, right = f"requires x {relation} y", f"requires y {relation} z"
    failure = f"cannot prove ensures contract for exit from {theorem}"
    unchanged_goal = (failure, f"x {relation} z.")
    controls = [
        NegativeControl(conclusion, reversed_goal, (failure, f"z {relation} x.")),
        NegativeControl(left, "", unchanged_goal),
        NegativeControl(right, "", unchanged_goal),
    ]
    if theorem == "le_trans":
        controls.insert(0, NegativeControl(conclusion, "ensures x < z", (failure, "x < z.")))
    else:
        controls.append(NegativeControl(left + "\n" + right,
                                        "requires x <= y\nrequires y <= z", unchanged_goal))
    for prefix in ("UInt", "Int"):
        for width in INTEGER_WIDTHS:
            carrier = f"{prefix}{width}"
            wrapper = "FixedWidth" + suffix
            if carrier == "UInt64" and theorem == "le_trans":
                wrapper = "UInt64LeTrans"
            yield Port(f"{carrier}.{theorem}", wrapper, f"{carrier.lower()}{suffix}",
                       controls, source_directory=f"arithmetic/fixed_width/{carrier.lower()}/{theorem}",
                       axiom_dependencies=("propext",))


PORTS = (
    *fixed_width_comparison_ports(),
    *fixed_width_order_equivalences(),
    *fixed_width_mask_order_ports(),
    *fixed_width_min_max_ports(),
    *fixed_width_bound_ports(),
    *fixed_width_ring_ports(),
    *fixed_width_bitwise_ports(),
    *fixed_width_bitwise_extrema_ports(),
    *fixed_width_cancellation_ports(),
    *integer_order_ports("le_trans", "<=", "LeTrans"),
    *integer_order_ports("lt_trans", "<", "LtTrans"),
)
