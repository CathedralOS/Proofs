//! Common saved-module verification and bounded, nameless term export.
use super::Result;
use mathematical_kernel::{
    Budget, Declaration, DeclarationKind, GenericPlainData, GenericPlainField, Level, Sort, Term,
    TermArena, TermHandle, check_signature,
};
use std::collections::BTreeSet;
use terminal_codec::{CanonicalTerminalArtifact, decode_mathematical_certificate};

// The receiver chooses the binding, never the artifact. Compare every type
// and binder of the family, both constructors and the dependent recursor.
fn check_list(arena: &mut TermArena, prefix: &[Declaration], first: u32) -> Result<()> {
    use GenericPlainField::{Parameter, Recursive};
    let shape = GenericPlainData::new(1, vec![vec![], vec![Parameter(0), Recursive]])
        .ok_or("invalid list schema")?;
    let expected = shape.declarations(arena, first);
    let actual = prefix
        .get(first as usize..first as usize + expected.len())
        .ok_or("missing list declaration block")?;
    for (a, e) in actual.iter().zip(expected) {
        if a.kind != e.kind
            || a.level_arity != e.level_arity
            || a.body.is_some()
            || !arena.structurally_equal(a.ty, e.ty)
        {
            return Err("different list declaration block".into());
        }
    }
    Ok(())
}

pub(super) struct Writer<'a> {
    arena: &'a TermArena,
    pub(super) declarations: BTreeSet<u32>,
    remaining: usize,
    list: Option<u32>,
}

fn parameter(level: &Level) -> Result<u32> {
    match level {
        Level::Parameter(n) => Ok(*n),
        _ => Err("unsupported level in application fragment".into()),
    }
}

impl<'a> Writer<'a> {
    pub(super) fn new(arena: &'a TermArena, remaining: usize) -> Self {
        Self {
            arena,
            declarations: BTreeSet::new(),
            remaining,
            list: None,
        }
    }

    fn term(&mut self, handle: TermHandle, depth: usize) -> Result<String> {
        if self.remaining == 0 || depth == 128 {
            return Err("proof exceeds export budget".into());
        }
        self.remaining -= 1;
        let node = self.arena.get(handle);
        let mut pair = |kind: &str, first, second| -> Result<String> {
            let a = self.term(first, depth + 1)?;
            let b = self.term(second, depth + 1)?;
            Ok(format!(r#"["{kind}",{a},{b}]"#))
        };
        match node {
            Term::Variable(i) => Ok(format!(r#"["var",{i}]"#)),
            Term::Sort(Sort::Type(level)) => Ok(format!(r#"["type",{}]"#, parameter(&level)?)),
            Term::Sort(Sort::Strict(level)) => Ok(format!(r#"["strict",{}]"#, parameter(&level)?)),
            Term::Pi { domain, codomain } => pair("pi", domain, codomain),
            Term::Lambda { domain, body } => pair("lambda", domain, body),
            Term::Apply { function, argument } => pair("apply", function, argument),
            Term::Constant {
                declaration,
                levels,
            } => {
                self.declarations.insert(declaration);
                let levels = levels.iter().map(parameter).collect::<Result<Vec<_>>>()?;
                if let Some(first) = self.list {
                    match (declaration.checked_sub(first), levels.as_slice()) {
                        (Some(0), [i]) => return Ok(format!(r#"["list",{i}]"#)),
                        (Some(3), [i, u]) => return Ok(format!(r#"["listRec",{i},{u}]"#)),
                        _ => (),
                    }
                }
                Ok(format!(r#"["const",{declaration},{levels:?}]"#))
            }
            _ => Err("unsupported term in application fragment".into()),
        }
    }

    pub(super) fn row(
        &mut self,
        index: u32,
        levels: u32,
        ty: TermHandle,
        body: TermHandle,
    ) -> Result<String> {
        let ty = self.term(ty, 0)?;
        let body = self.term(body, 0)?;
        Ok(format!(
            r#"{{"index":{index},"levels":{levels},"type":{ty},"body":{body}}}"#
        ))
    }
}

// This mode has no independent receiver statement. The consumer must compare
// every exported type and body with a separately compiled source module.
pub(super) fn module(psi: &[u8], list: Option<u32>) -> Result<String> {
    let artifact = CanonicalTerminalArtifact::from_bytes(psi)?;
    let mut found = None;
    for row in artifact
        .semantic_module()
        .types
        .mathematical_carriers
        .iter()
    {
        let mut key = decode_mathematical_certificate(&row.carrier_key)?;
        let cert = &key.certificate;
        let arena = &mut key.arena;
        let Term::Constant {
            declaration,
            levels,
        } = arena.get(cert.expected)
        else {
            return Err("expected a named data carrier".into());
        };
        let end = declaration as usize;
        if !levels.is_empty()
            || cert.level_arity != 0
            || !cert.context.is_empty()
            || !arena.structurally_equal(cert.term, cert.expected)
            || end >= cert.signature.len()
        {
            return Err("invalid carrier key".into());
        }
        let prefix = &cert.signature[..end];
        if !prefix.iter().any(|d| d.kind == DeclarationKind::Ordinary) {
            continue;
        }
        if found.is_some() {
            return Err("multiple definition-bearing carriers".into());
        }
        check_signature(arena, &cert.signature, &mut Budget::default())
            .map_err(|e| format!("invalid carrier signature: {e:?}"))?;
        if cert.signature.iter().any(Declaration::is_assumption) {
            return Err("unexpected axioms".into());
        }
        if let Some(first) = list {
            check_list(arena, prefix, first)?;
        }
        let mut writer = Writer::new(arena, 100_000);
        writer.list = list;
        let mut rows = Vec::new();
        let mut earlier = BTreeSet::new();
        for (i, entry) in prefix.iter().enumerate() {
            let index = i.try_into()?;
            if list.is_some_and(|first| first == index || first + 3 == index) {
                earlier.insert(index);
            }
            if entry.kind != DeclarationKind::Ordinary {
                continue;
            }
            rows.push(writer.row(
                index,
                entry.level_arity,
                entry.ty,
                entry.body.ok_or("missing proof body")?,
            )?);
            if !writer.declarations.is_subset(&earlier) {
                return Err("reference outside the checked definition prefix".into());
            }
            earlier.insert(index);
        }
        found = Some(format!("[{}]", rows.join(",")));
    }
    found.ok_or_else(|| "no definition-bearing carrier".into())
}
