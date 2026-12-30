//! The receiver's independent judgment, with no source parser or artifact input.

use mathematical_kernel::{Level, Sort, Term, TermArena, TermHandle};

pub enum Goal {
    Missing,
    WithoutConverse,
}

// Keep the specification in named binders. Only the translation to kernel
// indices has to count the anonymous hypotheses of an implication.
enum Type {
    Carrier,
    Strict,
    Var(&'static str),
    Cell(&'static str, &'static str),
    Pi(&'static str, Box<Type>, Box<Type>),
}

fn bind(name: &'static str, domain: Type, body: Type) -> Type {
    Type::Pi(name, Box::new(domain), Box::new(body))
}

fn arrow(domain: Type, result: Type) -> Type {
    bind("", domain, result)
}

pub fn statement(arena: &mut TermArena, goal: Goal) -> TermHandle {
    use Type::*;
    let negative = || arrow(Cell("x", "x"), Var("F"));
    let forward = bind("x", Var("A"), arrow(Cell("a", "x"), negative()));
    let result = match goal {
        Goal::Missing => Cell("a", "x"),
        // The altered converse is always true. Empty rows and a false F
        // satisfy both premises while falsifying the conclusion.
        Goal::WithoutConverse => negative(),
    };
    let backward = bind("x", Var("A"), arrow(negative(), result));
    let rows = arrow(Var("A"), arrow(Var("A"), Strict));
    let mut ty = arrow(forward, arrow(backward, Var("F")));
    for (name, domain) in [
        ("a", Var("A")),
        ("F", Strict),
        ("rows", rows),
        ("A", Carrier),
    ] {
        ty = bind(name, domain, ty);
    }
    ty.lower(arena, &mut Vec::new())
}

impl Type {
    fn lower(&self, arena: &mut TermArena, scope: &mut Vec<&'static str>) -> TermHandle {
        let term = match *self {
            Self::Carrier => Term::Sort(Sort::Type(Level::Parameter(0))),
            Self::Strict => Term::Sort(Sort::Strict(Level::Parameter(1))),
            Self::Var(name) => {
                let index = scope
                    .iter()
                    .rev()
                    .position(|&x| x == name)
                    .expect("receiver binder");
                Term::Variable(index as u32)
            }
            Self::Cell(row, column) => {
                let rows = Self::Var("rows").lower(arena, scope);
                let i = Self::Var(row).lower(arena, scope);
                let j = Self::Var(column).lower(arena, scope);
                return arena.apply_arguments(rows, &[i, j]);
            }
            Self::Pi(name, ref domain, ref codomain) => {
                let domain = domain.lower(arena, scope);
                scope.push(name);
                let codomain = codomain.lower(arena, scope);
                scope.pop();
                Term::Pi { domain, codomain }
            }
        };
        arena.insert(term)
    }
}
