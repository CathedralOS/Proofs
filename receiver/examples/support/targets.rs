//! Independently written receiver judgments and a false twin for each.
//! Neither the Omega source parser nor the saved artifact supplies the statement.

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
