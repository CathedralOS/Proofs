//! Export only the checked, reachable application fragment. No source names,
//! printed expressions or declarations from outside the proof enter the output.

use super::{Result, Target, verify};
use mathematical_kernel::DeclarationKind;
use terminal_codec::decode_mathematical_certificate;

#[path = "checked.rs"]
mod checked;

pub(super) fn module(psi: &[u8]) -> Result<String> {
    checked::module(psi, None)
}

pub(super) fn export(target: Target, bytes: &[u8]) -> Result<String> {
    verify(target, bytes)?;
    let proof = decode_mathematical_certificate(bytes)?;
    let cert = &proof.certificate;
    let mut writer = checked::Writer::new(&proof.arena, 50_000);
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
