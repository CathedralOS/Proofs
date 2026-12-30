"""Reference bindings and negative controls for logic."""
from ..compiled import compiled_statement
from ..model import NegativeControl, Port


def boolean_parameters(arity):
    return ", ".join(f"b{i}: bool" for i in range(arity))


def boolean_ports():
    names_by_arity = (
        (0, "not_false not_true"),
        (1, "and_false and_not_self and_self and_true false_and false_or not_and_self not_not "
            "not_or_self or_false or_not_self or_self or_true true_and true_or"),
        (2, "and_self_left and_self_right or_comm or_self_left or_self_right"),
        (3, "and_left_comm and_right_comm or_assoc or_left_comm or_right_comm"),
    )
    xor_by_arity = (
        (1, "false_xor not_xor_self true_xor xor_false xor_not_self xor_self xor_true"),
        (2, "not_xor not_xor_not xor_comm xor_not"),
        (3, "and_xor_distrib_left and_xor_distrib_right xor_assoc xor_left_comm xor_right_comm"),
    )
    iff_by_arity = (
        (1, "eq_false_imp_eq_true eq_true_imp_eq_false"),
        (2, "and_eq_false_iff and_eq_false_imp and_eq_left_iff_imp and_eq_right_iff_imp "
            "and_eq_true_iff coe_false_iff_false coe_false_iff_true coe_iff_coe coe_true_iff_false "
            "eq_and_self eq_iff_iff eq_self_and eq_self_or not_eq_eq_eq_not not_eq_not not_inj_iff "
            "not_not_eq or_eq_false_iff or_eq_left_iff_imp or_eq_true_iff"),
        (3, "xor_left_inj xor_right_inj"),
    )
    propext_only = {
        "and_eq_true_iff",
        "eq_iff_iff",
        "not_eq_eq_eq_not",
        "not_eq_not",
        "not_not_eq",
    }
    for source, groups in (("law.omg", names_by_arity), ("xor.omg", xor_by_arity), ("iff.omg", iff_by_arity)):
        for arity, names in groups:
            for name in names.split():
                prefix = f"public machine {name}({boolean_parameters(arity)})\nensures "
                diagnostic = (f"cannot prove ensures contract for exit from {name} at statement",)
                controls = [NegativeControl(prefix + "(", prefix + "!(", diagnostic)]
                if name == "and_xor_distrib_left":
                    controls.append(NegativeControl(
                        "ensures ((b0 && (b1 != b2)) == ((b0 && b1) != (b0 && b2)))",
                        "ensures ((b0 && (b1 != b2)) == ((b0 && b1) || (b0 && b2)))",
                        diagnostic,
                    ))
                if name in ("not_xor_not", "or_eq_true_iff"):
                    axioms = ("propext", "Quot.sound")
                elif name in propext_only:
                    axioms = ("propext",)
                else:
                    axioms = ()
                yield Port(
                    f"Bool.{name}", "BoolConnectives", name, controls, source_directory="logic/boolean/connectives",
                    source_name=source, compiled_boolean_form="equation", replay=False,
                    axiom_dependencies=axioms,
                )

    for form, names in (
        ("implications", "and_not_eq_right_iff_and eq_and_not_self eq_not_self_and eq_not_self_or "
                         "eq_or_not_self eq_or_self not_and_eq_left_iff_and not_or_eq_left_iff_and "
                         "or_eq_right_iff_imp or_not_eq_right_iff_and"),
        ("contrapositive", "and_or_inj_left_iff and_or_inj_right_iff"),
    ):
        for name in names.split():
            yield Port(f"Bool.{name}", "BoolConnectives", name, [], source_directory="logic/boolean/connectives",
                       source_name="implications.omg", compiled_boolean_form=form, replay=False)


def check_boolean_statement(port, report, source):
    row = compiled_statement(port, report)
    parameters = boolean_parameters(row["arity"])
    left, right = row["left"], row["right"]
    if port.compiled_boolean_form == "equation":
        header = f"public machine {port.lean_theorem}({parameters})\nensures ({left} == {right})"
        if source.count(header + "\n{") != 1:
            raise RuntimeError(f"Omega statement differs from Lean for {port.name}: {row}")
        return port.controls

    if port.compiled_boolean_form == "implications":
        backward = ("backward", right, left)
    elif port.compiled_boolean_form == "contrapositive":
        backward = ("backward_contrapositive", f"(!{left})", f"(!{right})")
    else:
        raise RuntimeError(f"Unknown Boolean statement form: {port.compiled_boolean_form}")
    controls = []
    for direction, premise, conclusion in (("forward", left, right), backward):
        machine = f"{port.lean_theorem}_{direction}"
        signature = f"public machine {machine}({parameters})\nrequires {premise}\nensures "
        header = signature + conclusion
        if source.count(header + "\n{") != 1:
            raise RuntimeError(f"Omega {direction} implication differs from Lean for {port.name}: {row}")
        controls.append(NegativeControl(header, signature + f"(!{conclusion})",
                                        (f"cannot prove ensures contract for exit from {machine} at statement",)))
    return controls


def boolean_set_ports():
    module = "Mathlib.Data.Bool.Set"
    def scalar(machine, old, new):
        return NegativeControl("ensures " + old, "ensures " + new,
                               ("cannot prove ensures contract", machine))
    def generic(old, new):
        return NegativeControl(old, new, ("ArgumentTypeMismatch",))
    for name, wrapper, private_wrapper, source, controls in [
        ("Bool.univ_eq", "allBooleans", "privateUniverse", "membership.omg", [
            scalar("universe", "(x == false) || (x == true)", "x == false"),
            scalar("universe", "(x == false) || (x == true)", "x == true"),
        ]),
        ("Bool.compl_singleton", "complement", "privateComplement", "membership.omg", [
            scalar("complement", "(x != b) == (x == !b)", "(x != b) == (x == b)"),
            scalar("complement", "(x != b) == (x == !b)", "(x != b) == (x == false)"),
        ]),
        ("Bool.range_eq", "image", "privateImage", "image.omg", [
            generic("at_b: outputs(y, f(b)), left:", "at_b: outputs(y, y), left:"),
            generic("pair: (outputs(y, f(off)) -> Q)", "pair: (outputs(y, y) -> Q)"),
        ]),
    ]:
        for upstream, theorem in [(name, wrapper), (f"_private.{module}.0.{name}._proof_1_1", private_wrapper)]:
            yield Port(upstream, "MathlibBooleanSets", "BooleanSets." + theorem, controls,
                       mathlib_module=module, source_directory="logic/boolean/sets", source_name=source,
                       axiom_dependencies=("propext", "Classical.choice", "Quot.sound"), replay=False)


PORTS = (
    Port("Function.cantor_surjective", "Cantor", "Cantor.cantor", [
        NegativeControl("forward(p, p)", "p", (
            "the mathematical declaration `refute` is not well formed", "TypeMismatch")),
        NegativeControl("forward(a), backward(a)", "forward(a), forward(a)", (
            "the mathematical declaration `missing` is not well formed", "ArgumentTypeMismatch")),
    ], source_directory="logic/diagonal", source_name="cantor.omg",
        mathlib_module="Mathlib.Logic.Function.Basic", replay=False),
    *boolean_ports(),
    Port(
        "Eq.symm", "EqSymm", "eqSymm",
        [
            NegativeControl("requires |proof|::Identity::<T>($x, $y)", "", (
                "cannot prove ensures contract for exit from eq_symm",
                "no available equality proves the stated Identity",
            )),
            NegativeControl("ensures |proof|::Identity::<T>($y, $x)", "ensures !|proof|::Identity::<T>($y, $x)", (
                "!|proof|::Identity::<T>($y, $x).", "the goal is false",
            )),
        ],
        source_directory="logic/equality/symm",
        source_name="generic.omg",
        replay=False,
    ),
    Port(
        "Eq.symm.Bool", "EqSymm", "eqSymmBool",
        [
            NegativeControl("ensures y == x", "ensures y != x", (
                "cannot prove ensures contract for exit from eq_symm", "y != x",
            )),
            NegativeControl("requires x == y", "", (
                "cannot prove ensures contract for exit from eq_symm", "y == x",
            )),
        ],
        source_directory="logic/equality/symm_bool",
    ),
    *boolean_set_ports(),
    Port(
        "Bool.not_and", "BoolAlgebra", "boolNotAnd",
        [
            NegativeControl("ensures !(x && y) == (!x || !y)", "ensures !(x && y) == x", (
                "cannot prove ensures contract for exit from not_and",
            )),
            NegativeControl("transition !(x && y) { true -> yes(), false -> no() }", "", (
                "cannot prove ensures contract for exit from not_and",
            )),
        ],
        source_directory="logic/boolean/algebra",
        replay=False,
    ),
    Port(
        "Bool.not_or", "BoolAlgebra", "boolNotOr",
        [
            NegativeControl("ensures !(x || y) == (!x && !y)", "ensures !(x || y) == x", (
                "cannot prove ensures contract for exit from not_or",
            )),
            NegativeControl("transition !(x || y) { true -> yes(), false -> no() }", "", (
                "cannot prove ensures contract for exit from not_or",
            )),
        ],
        source_directory="logic/boolean/algebra",
        replay=False,
    ),
    Port(
        "Bool.and_or_distrib_left", "BoolAlgebra", "boolAndOrDistribLeft",
        [
            NegativeControl("ensures (x && (y || z)) == ((x && y) || (x && z))", "ensures (x && (y || z)) == x", (
                "cannot prove ensures contract for exit from and_or_distrib_left",
            )),
            NegativeControl("transition (x && (y || z)) { true -> yes(), false -> no() }", "", (
                "cannot prove ensures contract for exit from and_or_distrib_left",
            )),
        ],
        source_directory="logic/boolean/algebra",
        replay=False,
    ),
    Port(
        "Bool.and_or_distrib_right", "BoolAlgebra", "boolAndOrDistribRight",
        [
            NegativeControl("ensures ((x || y) && z) == ((x && z) || (y && z))", "ensures ((x || y) && z) == z", (
                "cannot prove ensures contract for exit from and_or_distrib_right",
            )),
            NegativeControl("transition ((x || y) && z) { true -> yes(), false -> no() }", "", (
                "cannot prove ensures contract for exit from and_or_distrib_right",
            )),
        ],
        source_directory="logic/boolean/algebra",
        replay=False,
    ),
    Port(
        "Bool.or_and_distrib_left", "BoolAlgebra", "boolOrAndDistribLeft",
        [
            NegativeControl("ensures (x || (y && z)) == ((x || y) && (x || z))", "ensures (x || (y && z)) == x", (
                "cannot prove ensures contract for exit from or_and_distrib_left",
            )),
            NegativeControl("transition (x || (y && z)) { true -> yes(), false -> no() }", "", (
                "cannot prove ensures contract for exit from or_and_distrib_left",
            )),
        ],
        source_directory="logic/boolean/algebra",
        replay=False,
    ),
    Port(
        "Bool.or_and_distrib_right", "BoolAlgebra", "boolOrAndDistribRight",
        [
            NegativeControl("ensures ((x && y) || z) == ((x || z) && (y || z))", "ensures ((x && y) || z) == z", (
                "cannot prove ensures contract for exit from or_and_distrib_right",
            )),
            NegativeControl("transition ((x && y) || z) { true -> yes(), false -> no() }", "", (
                "cannot prove ensures contract for exit from or_and_distrib_right",
            )),
        ],
        source_directory="logic/boolean/algebra",
        replay=False,
    ),
    Port(
        "Bool.and_comm", "BoolAndComm", "boolAndComm",
        [
            NegativeControl("(y && x)", "(y || x)", (
                "cannot prove ensures contract for exit from and_comm", "x && y == y || x",
            )),
        ],
        source_directory="logic/boolean/and_comm",
    ),
    Port(
        "Bool.and_assoc", "BoolAndAssoc", "boolAndAssoc",
        [
            NegativeControl("(y && z)", "(y || z)", (
                "cannot prove ensures contract for exit from and_assoc", "x && y && z == x && y || z",
            )),
        ],
        source_directory="logic/boolean/and_assoc",
    ),
    Port(
        "Eq.trans", "EqTrans", "eqTrans",
        [
            NegativeControl("requires |proof|::Identity::<T>($y, $z)", "", (
                "cannot prove ensures contract for exit from eq_trans",
                "no available equality proves the stated Identity",
            )),
        ],
        source_directory="logic/equality/trans",
        source_name="generic.omg",
        replay=False,
    ),
    Port(
        "Eq.trans.Bool", "EqTrans", "eqTransBool",
        [
            NegativeControl("ensures x == z", "ensures x != z", (
                "cannot prove ensures contract for exit from eq_trans", "x != z",
            )),
            NegativeControl("requires y == z", "", (
                "cannot prove ensures contract for exit from eq_trans", "x == z",
            )),
        ],
        source_directory="logic/equality/trans_bool",
    ),
)
