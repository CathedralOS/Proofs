"""Reference bindings and negative controls for algebra."""
from ..model import NegativeControl, Port


PORTS = (
    Port(
        "mul_assoc", "MathlibSemigroup", "mathlibMulAssoc",
        [
            NegativeControl("S::mul(a, S::mul(b, c))", "S::mul(a, S::mul(a, c))", (
                "cannot prove ensures contract for exit from mul_assoc", "no available equality",
            )),
            NegativeControl("mul(a, mul(b, c)));", "mul(mul(a, b), c));", (
                "cannot prove ensures contract for exit from mul_assoc", "no available equality",
            )),
        ],
        source_directory="algebra/semigroup/associativity", mathlib_module="Mathlib.Algebra.Group.Basic", replay=False,
    ),
    Port(
        "mul_left_comm", "MathlibSemigroup", "mathlibMulLeftComm",
        [
            NegativeControl("Ops::mul($b, Ops::mul($a, $c))", "Ops::mul($b, Ops::mul($b, $c))", (
                "cannot prove ensures contract for exit from mul_left_comm", "no available equality",
            )),
            NegativeControl("Ops::mul_assoc(a, b, c);", "", (
                "cannot prove ensures contract for exit from mul_left_comm", "no available equality",
            )),
            NegativeControl("Ops::mul_comm(a, b);", "", (
                "cannot prove ensures contract for exit from mul_left_comm", "no available equality",
            )),
            NegativeControl("Ops::mul_assoc(b, a, c);", "", (
                "cannot prove ensures contract for exit from mul_left_comm", "no available equality",
            )),
        ],
        source_directory="algebra/semigroup/left_commutativity", mathlib_module="Mathlib.Algebra.Group.Basic", replay=False,
    ),
    Port(
        "mul_left_comm.Bool", "MathlibSemigroup", "andMulLeftComm",
        [
            NegativeControl("use and.omg as instance;", "use left_projection.omg as instance;", (
                "cannot prove ensures contract for exit from BoolProduct::mul_comm",
                "no available equality proves the stated Identity",
            )),
            NegativeControl("|instance|::BoolProduct::mul($a, $c)))",
                            "|instance|::BoolProduct::mul($b, $c)))", (
                "cannot prove ensures contract for exit from use_left_comm",
                "no available equality proves the stated Identity",
            )),
        ],
        source_directory="algebra/semigroup/left_commutativity", source_name="boolean.omg",
        source_dependencies=("law.omg", "and.omg", "left_projection.omg"),
        mathlib_module="Mathlib.Algebra.Group.Basic", replay=False, run_source=True,
    ),
    Port(
        "mul_right_comm", "MathlibSemigroup", "mulRightComm",
        [NegativeControl("Ops::mul(Ops::mul($a, $c), $b))", "Ops::mul(Ops::mul($a, $c), $a))", (
            "cannot prove ensures contract for exit from mul_right_comm at statement", "no available equality",
        ))],
        source_directory="algebra/semigroup/left_commutativity", source_name="permutations.omg", source_dependencies=("law.omg",),
        mathlib_module="Mathlib.Algebra.Group.Basic", replay=False,
    ),
    Port(
        "mul_rotate", "MathlibSemigroup", "mulRotate",
        [NegativeControl("Ops::mul(Ops::mul($b, $c), $a))", "Ops::mul(Ops::mul($b, $c), $c))", (
            "cannot prove ensures contract for exit from mul_rotate at statement", "no available equality",
        ))],
        source_directory="algebra/semigroup/left_commutativity", source_name="permutations.omg", source_dependencies=("law.omg",),
        mathlib_module="Mathlib.Algebra.Group.Basic", replay=False,
        axiom_dependencies=("propext",),
    ),
    Port(
        "mul_rotate'", "MathlibSemigroup", "mulRotateRight",
        [NegativeControl("Ops::mul($b, Ops::mul($c, $a)))", "Ops::mul($b, Ops::mul($c, $c)))", (
            "cannot prove ensures contract for exit from mul_rotate_right at statement", "no available equality",
        ))],
        source_directory="algebra/semigroup/left_commutativity", source_name="permutations.omg", source_dependencies=("law.omg",),
        mathlib_module="Mathlib.Algebra.Group.Basic", replay=False,
        axiom_dependencies=("propext",),
    ),
    Port(
        "mul_mul_mul_comm'", "MathlibSemigroup", "mulMulMulCommLeft",
        [NegativeControl("Ops::mul(Ops::mul(Ops::mul($a, $c), $b), $d))", "Ops::mul(Ops::mul(Ops::mul($a, $c), $b), $b))", (
            "cannot prove ensures contract for exit from mul_mul_mul_comm_left at statement", "no available equality",
        ))],
        source_directory="algebra/semigroup/left_commutativity", source_name="permutations.omg", source_dependencies=("law.omg",),
        mathlib_module="Mathlib.Algebra.Group.Basic", replay=False,
        axiom_dependencies=("propext", "Classical.choice", "Quot.sound"),
    ),
)
