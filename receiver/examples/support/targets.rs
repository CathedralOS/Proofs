//! Independently written receiver judgments and a false twin for each.
//! Neither the Omega source parser nor the saved artifact supplies the statement.

#[path = "projectors.rs"]
mod projectors;
#[path = "types.rs"]
mod types;
use mathematical_kernel::{TermArena, TermHandle};
use types::{Type, Type::*, arrow, bind, forall};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Goal {
    Required,
    Changed,
}

#[derive(Clone, Copy)]
pub struct Target {
    pub name: &'static str,
    pub levels: u32,
    statement: fn(Goal) -> Type,
}

impl Target {
    pub fn get(name: &str) -> Option<Self> {
        [
            Self {
                name: "missing",
                levels: 2,
                statement: missing,
            },
            Self {
                name: "reflect_zero",
                levels: 1,
                statement: reflect_zero,
            },
            Self {
                name: "impossible",
                levels: 2,
                statement: impossible,
            },
            Self {
                name: "product_idempotent",
                levels: 2,
                statement: projectors::idempotent,
            },
            Self {
                name: "product_symmetric",
                levels: 2,
                statement: projectors::symmetric,
            },
            Self {
                name: "avoid",
                levels: 4,
                statement: avoid,
            },
        ]
        .into_iter()
        .find(|target| target.name == name)
    }

    pub fn build(self, arena: &mut TermArena, goal: Goal) -> TermHandle {
        (self.statement)(goal).lower(arena, &mut Vec::new())
    }
}

fn missing(goal: Goal) -> Type {
    let cell = |i, j| App("rows", vec![Var(i), Var(j)]);
    let negative = || arrow(cell("x", "x"), Var("F"));
    let forward = bind("x", Var("A"), arrow(cell("a", "x"), negative()));
    let result = match goal {
        Goal::Required => cell("a", "x"),
        // Empty rows and a false F satisfy the altered premises.
        Goal::Changed => negative(),
    };
    let backward = bind("x", Var("A"), arrow(negative(), result));
    forall(
        [
            ("A", Carrier(0)),
            ("rows", arrow(Var("A"), arrow(Var("A"), Strict(1)))),
            ("F", Strict(1)),
            ("a", Var("A")),
            ("forward", forward),
            ("backward", backward),
        ],
        Var("F"),
    )
}

fn reflect_zero(goal: Goal) -> Type {
    // Without the lower bound, Lower and Line can both be false.
    let reverse = match goal {
        Goal::Required => arrow(Var("Inverse"), Var("Lower")),
        Goal::Changed => arrow(Var("Inverse"), Var("Inverse")),
    };
    forall(
        [
            ("Original", Strict(0)),
            ("Primitive", Strict(0)),
            ("Completed", Strict(0)),
            ("Reflected", Strict(0)),
            ("Inverse", Strict(0)),
            ("Upper", Strict(0)),
            ("Lower", Strict(0)),
            ("Line", Strict(0)),
            ("descend", arrow(Var("Original"), Var("Primitive"))),
            ("complete", arrow(Var("Primitive"), Var("Completed"))),
            ("reflect", arrow(Var("Completed"), Var("Reflected"))),
            ("divide", arrow(Var("Reflected"), Var("Inverse"))),
            ("direct", arrow(Var("Primitive"), Var("Upper"))),
            ("reverse", reverse),
            (
                "meet",
                arrow(Var("Upper"), arrow(Var("Lower"), Var("Line"))),
            ),
            ("zero", Var("Original")),
        ],
        Var("Line"),
    )
}

fn avoid(goal: Goal) -> Type {
    let point = || App("path", vec![Var("t")]);
    let destination = match goal {
        Goal::Required => Var("q"),
        // Identity transport allows a path point in a piece that excludes q.
        Goal::Changed => point(),
    };
    let same = bind(
        "predicate",
        arrow(Var("X"), Strict(3)),
        arrow(
            App("predicate", vec![point()]),
            App("predicate", vec![destination]),
        ),
    );
    let outside = bind(
        "i",
        Var("I"),
        arrow(App("piece", vec![Var("i"), Var("q")]), Var("F")),
    );
    forall(
        [
            ("X", Carrier(0)),
            ("T", Carrier(1)),
            ("I", Carrier(2)),
            ("path", arrow(Var("T"), Var("X"))),
            ("piece", arrow(Var("I"), arrow(Var("X"), Strict(3)))),
            ("q", Var("X")),
            ("F", Strict(3)),
            ("outside", outside),
            ("t", Var("T")),
            ("index", Var("I")),
            ("inside", App("piece", vec![Var("index"), point()])),
            ("same", same),
        ],
        Var("F"),
    )
}

// The algebraic core of Euler factor nonvanishing. A vanishing factor
// 1 - a * b⁻¹ identifies a small value with a large one.
fn impossible(goal: Goal) -> Type {
    let carrier = || Var("X");
    let binary = || arrow(carrier(), arrow(carrier(), carrier()));
    let predicate = || arrow(carrier(), Strict(1));
    let pair = |body| forall([("x", carrier()), ("y", carrier())], body);
    let triple = |body| pair(bind("z", carrier(), body));
    let same = |a, b| App("same", vec![a, b]);
    let mul = |a, b| App("mul", vec![a, b]);
    let sub = |a, b| App("sub", vec![a, b]);
    let inverse = |a| App("inverse", vec![a]);
    let small = |x| App("small", vec![x]);
    let large = |x| App("large", vec![x]);
    let nz = |x| App("nz", vec![x]);
    let x = || Var("x");
    let y = || Var("y");
    let z = || Var("z");
    let one = || Var("one");
    let zero = || Var("zero");
    let failure = || Var("F");
    let unit = mul(Var("a"), inverse(Var("b")));
    let factor = match goal {
        Goal::Required => sub(one(), unit),
        Goal::Changed => sub(one(), mul(Var("a"), Var("b"))),
    };
    forall(
        [
            ("X", Carrier(0)),
            ("zero", carrier()),
            ("one", carrier()),
            ("sub", binary()),
            ("mul", binary()),
            ("inverse", arrow(carrier(), carrier())),
            ("same", arrow(carrier(), predicate())),
            ("nz", predicate()),
            ("small", predicate()),
            ("large", predicate()),
            ("F", Strict(1)),
            (
                "transitive",
                triple(arrow(same(x(), y()), arrow(same(y(), z()), same(x(), z())))),
            ),
            (
                "right",
                triple(arrow(same(x(), y()), same(mul(x(), z()), mul(y(), z())))),
            ),
            (
                "left",
                triple(arrow(same(x(), y()), same(mul(z(), x()), mul(z(), y())))),
            ),
            (
                "assoc",
                triple(same(mul(mul(x(), y()), z()), mul(x(), mul(y(), z())))),
            ),
            (
                "left_unit",
                bind("x", carrier(), same(x(), mul(one(), x()))),
            ),
            (
                "right_unit",
                bind("x", carrier(), same(mul(x(), one()), x())),
            ),
            (
                "cancel",
                bind(
                    "x",
                    carrier(),
                    arrow(nz(x()), same(mul(inverse(x()), x()), one())),
                ),
            ),
            (
                "difference",
                pair(arrow(same(sub(x(), y()), zero()), same(x(), y()))),
            ),
            (
                "nonzero",
                bind(
                    "x",
                    carrier(),
                    arrow(arrow(same(x(), zero()), failure()), nz(x())),
                ),
            ),
            (
                "transport",
                pair(arrow(same(x(), y()), arrow(small(y()), small(x())))),
            ),
            (
                "disjoint",
                bind(
                    "x",
                    carrier(),
                    arrow(small(x()), arrow(large(x()), failure())),
                ),
            ),
            ("bottom", small(zero())),
            ("a", carrier()),
            ("b", carrier()),
            ("bounded", small(Var("a"))),
            ("grows", large(Var("b"))),
            ("vanish", same(factor, zero())),
        ],
        failure(),
    )
}
