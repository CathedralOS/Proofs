//! Recover a transparent mathematical definition from a saved Psi carrier
//! signature. Verify its body against a separately written mathematical target.

#[path = "support/targets.rs"]
mod targets;
#[path = "support/terms.rs"]
mod terms;

use mathematical_kernel::{
    Budget, CoreError, Declaration, DeclarationKind, Level, MathematicalCertificate, Term,
    certificate_assumption_closure, check_signature, verify_mathematical_certificate,
};
use std::{error::Error, fs, io::Write};
use targets::{Goal, Target};
use terminal_codec::{
    CanonicalTerminalArtifact, decode_mathematical_certificate, encode_mathematical_certificate,
};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

fn extract(target: Target, psi: &[u8]) -> Result<Vec<u8>> {
    let artifact = CanonicalTerminalArtifact::from_bytes(psi)?;
    let module = artifact.semantic_module();
    let mut found = None;
    for (row_number, row) in module.types.mathematical_carriers.iter().enumerate() {
        let mut key = decode_mathematical_certificate(&row.carrier_key)?;
        let arena = &mut key.arena;
        let carrier = &key.certificate;
        let goal = target.build(arena, Goal::Required);
        let signature = &carrier.signature;
        for (i, declaration) in signature.iter().enumerate() {
            if declaration.kind != DeclarationKind::Ordinary
                || declaration.level_arity != target.levels
                || !arena.structurally_equal(declaration.ty, goal)
            {
                continue;
            }
            if found.is_some() {
                return Err("ambiguous declaration".into());
            }
            // A carrier key names a type, not a proof of that type. This
            // record must have the selected definition in its earlier prefix.
            let Term::Constant {
                declaration: index,
                levels,
            } = arena.get(carrier.expected)
            else {
                return Err("expected a named data carrier".into());
            };
            if !levels.is_empty()
                || carrier.level_arity != 0
                || !carrier.context.is_empty()
                || !arena.structurally_equal(carrier.term, carrier.expected)
                || index as usize <= i
                || index as usize >= signature.len()
            {
                return Err("invalid carrier key".into());
            }
            check_signature(arena, signature, &mut Budget::default())
                .map_err(|e| format!("invalid carrier signature: {e:?}"))?;
            let proof = MathematicalCertificate {
                signature: signature[..i].to_vec(),
                level_arity: declaration.level_arity,
                context: vec![],
                term: declaration.body.ok_or("the target is an assumption")?,
                expected: declaration.ty,
            };
            let bytes = encode_mathematical_certificate(arena, &proof)?;
            verify(target, &bytes)?;
            let identity = module
                .identities
                .text(row.type_identity)
                .ok_or("missing carrier identity")?;
            println!("verified declaration {i} in mathematical carrier {row_number} ({identity})");
            found = Some(bytes);
        }
    }
    found.ok_or_else(|| "no declaration with the exact target".into())
}

fn verify(target: Target, bytes: &[u8]) -> Result<()> {
    let mut proof = decode_mathematical_certificate(bytes)?;
    let arena = &mut proof.arena;
    let cert = &mut proof.certificate;
    let required = target.build(arena, Goal::Required);
    if cert.level_arity != target.levels
        || !cert.context.is_empty()
        || !arena.structurally_equal(cert.expected, required)
    {
        return Err("different judgment".into());
    }
    cert.expected = required;
    verify_mathematical_certificate(arena, cert, &mut Budget::default())
        .map_err(|e| format!("kernel refusal: {e:?}"))?;
    if !certificate_assumption_closure(arena, cert).is_empty()
        || cert.signature.iter().any(Declaration::is_assumption)
    {
        return Err("unexpected axioms".into());
    }
    Ok(())
}

fn refuse(target: Target, bytes: &[u8], reason: &str) -> Result<()> {
    match verify(target, bytes) {
        Err(error) if error.to_string().starts_with(reason) => Ok(()),
        other => Err(format!("expected {reason}, got {other:?}").into()),
    }
}

fn controls(target: Target, bytes: &[u8]) -> Result<()> {
    verify(target, bytes)?;
    let mut proof = decode_mathematical_certificate(bytes)?;
    let arena = &mut proof.arena;
    let cert = &proof.certificate;

    let mut changed = cert.clone();
    changed.expected = target.build(arena, Goal::Changed);
    match verify_mathematical_certificate(arena, &changed, &mut Budget::default()) {
        Err(CoreError::TypeMismatch { .. }) => {}
        other => return Err(format!("unexpected altered premise verdict: {other:?}").into()),
    }
    refuse(
        target,
        &encode_mathematical_certificate(arena, &changed)?,
        "different judgment",
    )?;

    let mut invalid = cert.clone();
    invalid.term = cert.expected;
    refuse(
        target,
        &encode_mathematical_certificate(arena, &invalid)?,
        "kernel refusal: TypeMismatch",
    )?;

    // An axiom of exactly the right type is accepted by the kernel under
    // its own signature. It must fail the receiver's separate trust policy.
    let mut assumed = cert.clone();
    assumed.signature = vec![Declaration::assumption(target.levels, cert.expected)];
    assumed.term = arena.insert(Term::Constant {
        declaration: 0,
        levels: (0..target.levels).map(Level::Parameter).collect(),
    });
    verify_mathematical_certificate(arena, &assumed, &mut Budget::default())
        .map_err(|e| format!("ill-formed axiom control: {e:?}"))?;
    refuse(
        target,
        &encode_mathematical_certificate(arena, &assumed)?,
        "unexpected axioms",
    )?;

    let mut unused = cert.clone();
    unused
        .signature
        .push(Declaration::assumption(target.levels, cert.expected));
    refuse(
        target,
        &encode_mathematical_certificate(arena, &unused)?,
        "unexpected axioms",
    )?;
    println!("refused changed premise, invalid proof body, direct axiom and unused axiom");
    Ok(())
}

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if let [command, input] = args.as_slice()
        && command == "module"
    {
        println!("{}", terms::module(&fs::read(input)?)?);
        return Ok(());
    }
    let (name, action) = args
        .split_first()
        .ok_or("expected a target name or module FILE.psi")?;
    let target = Target::get(name).ok_or("unknown receiver target")?;
    match action {
        [cmd, psi, output] if cmd == "extract" => {
            let bytes = extract(target, &fs::read(psi)?)?;
            fs::File::create_new(output)?.write_all(&bytes)?;
        }
        [cmd, path] if cmd == "verify" => {
            verify(target, &fs::read(path)?)?;
            println!("{} accepted with level arity {} and no axioms", target.name, target.levels);
        }
        [cmd, path] if cmd == "terms" => println!("{}", terms::export(target, &fs::read(path)?)?),
        [cmd, path] if cmd == "controls" => controls(target, &fs::read(path)?)?,
        _ => return Err("usage: definitions TARGET extract INPUT.psi NEW.certificate | verify FILE | controls FILE | terms FILE".into()),
    }
    Ok(())
}
