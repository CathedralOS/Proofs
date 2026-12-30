//! Export only the checked, reachable application fragment. No source names,
//! printed expressions or declarations from outside the proof enter the output.

use super::{Result, Target, verify};
use mathematical_kernel::{DeclarationKind, Level, Sort, Term, TermArena, TermHandle};
use std::collections::BTreeSet;
use terminal_codec::decode_mathematical_certificate;

struct Writer<'a> {
    arena: &'a TermArena,
    declarations: BTreeSet<u32>,
    remaining: usize,
}

fn parameter(level: &Level) -> Result<u32> {
    match level {
        Level::Parameter(n) => Ok(*n),
        _ => Err("unsupported level in application fragment".into()),
    }
}

impl Writer<'_> {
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
                Ok(format!(r#"["const",{declaration},{levels:?}]"#))
            }
            _ => Err("unsupported term in application fragment".into()),
        }
    }

    fn row(&mut self, index: u32, levels: u32, ty: TermHandle, body: TermHandle) -> Result<String> {
        let ty = self.term(ty, 0)?;
        let body = self.term(body, 0)?;
        Ok(format!(
            r#"{{"index":{index},"levels":{levels},"type":{ty},"body":{body}}}"#
        ))
    }
}

pub(super) fn export(target: Target, bytes: &[u8]) -> Result<String> {
    verify(target, bytes)?;
    let proof = decode_mathematical_certificate(bytes)?;
    let cert = &proof.certificate;
    let mut writer = Writer {
        arena: &proof.arena,
        declarations: BTreeSet::new(),
        remaining: 50_000,
    };
    let mut rows = vec![writer.row(
        cert.signature.len().try_into()?,
        cert.level_arity,
        cert.expected,
        cert.term,
    )?];
    while let Some(index) = writer.declarations.pop_last() {
        let d = cert.signature.get(index as usize).ok_or("unknown helper")?;
        if d.kind != DeclarationKind::Ordinary {
            return Err("only transparent helper definitions are supported".into());
        }
        rows.push(writer.row(
            index,
            d.level_arity,
            d.ty,
            d.body.ok_or("missing helper body")?,
        )?);
        if writer
            .declarations
            .last()
            .is_some_and(|&next| next >= index)
        {
            return Err("expected a strictly earlier helper".into());
        }
    }
    rows.reverse();
    Ok(format!("[{}]", rows.join(",")))
}

// This mode has no independent receiver statement. The consumer must compare
// every exported type and body with a separately compiled source module.
pub(super) fn module(psi: &[u8]) -> Result<String> {
    use super::{Budget, CanonicalTerminalArtifact, Declaration, check_signature};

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
        let mut writer = Writer {
            arena,
            declarations: BTreeSet::new(),
            remaining: 100_000,
        };
        let mut rows = Vec::new();
        let mut earlier = BTreeSet::new();
        for (i, entry) in prefix.iter().enumerate() {
            if entry.kind != DeclarationKind::Ordinary {
                continue;
            }
            let index = i.try_into()?;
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
