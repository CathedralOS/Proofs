//! Independent named types. Only this translation to kernel indices needs
//! to count the anonymous hypotheses of an implication.

use mathematical_kernel::{Level, Sort, Term, TermArena, TermHandle};

pub(super) enum Type {
    Carrier(u32),
    Strict(u32),
    Var(&'static str),
    App(&'static str, Vec<Type>),
    Pi(&'static str, Box<Type>, Box<Type>),
}

pub(super) fn bind(name: &'static str, domain: Type, body: Type) -> Type {
    Type::Pi(name, Box::new(domain), Box::new(body))
}

pub(super) fn arrow(domain: Type, result: Type) -> Type {
    bind("", domain, result)
}

pub(super) fn forall<const N: usize>(params: [(&'static str, Type); N], result: Type) -> Type {
    params
        .into_iter()
        .rev()
        .fold(result, |body, (name, domain)| bind(name, domain, body))
}

impl Type {
    pub(super) fn lower(&self, arena: &mut TermArena, scope: &mut Vec<&'static str>) -> TermHandle {
        let term = match *self {
            Self::Carrier(level) => Term::Sort(Sort::Type(Level::Parameter(level))),
            Self::Strict(level) => Term::Sort(Sort::Strict(Level::Parameter(level))),
            Self::Var(name) => {
                let index = scope
                    .iter()
                    .rev()
                    .position(|&x| x == name)
                    .expect("receiver binder");
                Term::Variable(index as u32)
            }
            Self::App(name, ref args) => {
                let function = Self::Var(name).lower(arena, scope);
                let arguments: Vec<_> = args.iter().map(|term| term.lower(arena, scope)).collect();
                return arena.apply_arguments(function, &arguments);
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
