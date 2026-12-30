//! Two judgments for commuting operators. The product laws are shared,
//! but neither proof has the other statement among its hypotheses.
use super::{Goal, Type, Type::*, arrow, forall};

fn carrier() -> Type {
    Carrier(0)
}

fn binary(result: Type) -> Type {
    arrow(Var("X"), arrow(Var("X"), result))
}

fn mul(a: Type, b: Type) -> Type {
    App("mul", vec![a, b])
}

fn same(a: Type, b: Type) -> Type {
    App("same", vec![a, b])
}

fn adj(a: Type) -> Type {
    App("adj", vec![a])
}

fn triple(body: Type) -> Type {
    forall([("a", Var("X")), ("b", Var("X")), ("c", Var("X"))], body)
}

fn chain() -> Type {
    triple(arrow(
        same(Var("a"), Var("b")),
        arrow(same(Var("b"), Var("c")), same(Var("a"), Var("c"))),
    ))
}

fn pq() -> Type {
    mul(Var("p"), Var("q"))
}

fn commute() -> Type {
    same(mul(Var("q"), Var("p")), pq())
}

pub(super) fn idempotent(goal: Goal) -> Type {
    let a = || Var("a");
    let b = || Var("b");
    let c = || Var("c");
    let left = || mul(mul(a(), b()), c());
    let right = || mul(a(), mul(b(), c()));
    let square_q = mul(Var("q"), Var("q"));
    let result = match goal {
        Goal::Required => Var("q"),
        // With ordinary multiplication, p = 1 and q = 2 refute this variant.
        Goal::Changed => mul(Var("q"), Var("q")),
    };
    forall(
        [
            ("X", carrier()),
            ("mul", binary(Var("X"))),
            ("same", binary(Strict(1))),
            ("chain", chain()),
            (
                "left",
                triple(arrow(same(b(), c()), same(mul(a(), b()), mul(a(), c())))),
            ),
            (
                "right",
                triple(arrow(same(a(), b()), same(mul(a(), c()), mul(b(), c())))),
            ),
            ("assoc", triple(same(left(), right()))),
            ("regroup", triple(same(right(), left()))),
            ("p", Var("X")),
            ("q", Var("X")),
            ("commute", commute()),
            ("square_p", same(mul(Var("p"), Var("p")), Var("p"))),
            ("square_q", same(square_q, result)),
        ],
        same(mul(pq(), pq()), pq()),
    )
}

pub(super) fn symmetric(goal: Goal) -> Type {
    let a = || Var("a");
    let b = || Var("b");
    let c = || Var("c");
    let d = || Var("d");
    let result = match goal {
        Goal::Required => Var("q"),
        // For transpose, take p = I and any nonsymmetric matrix q.
        Goal::Changed => adj(Var("q")),
    };
    let congr = triple(super::bind(
        "d",
        Var("X"),
        arrow(
            same(a(), c()),
            arrow(same(b(), d()), same(mul(a(), b()), mul(c(), d()))),
        ),
    ));
    let reverse = forall(
        [("a", Var("X")), ("b", Var("X"))],
        same(adj(mul(a(), b())), mul(adj(b()), adj(a()))),
    );
    forall(
        [
            ("X", carrier()),
            ("mul", binary(Var("X"))),
            ("adj", arrow(Var("X"), Var("X"))),
            ("same", binary(Strict(1))),
            ("chain", chain()),
            ("congr", congr),
            ("reverse", reverse),
            ("p", Var("X")),
            ("q", Var("X")),
            ("commute", commute()),
            ("fixed_p", same(adj(Var("p")), Var("p"))),
            ("fixed_q", same(adj(Var("q")), result)),
        ],
        same(adj(pq()), pq()),
    )
}
