//! Check a saved traversal. Only the generic List block at 5..9 may supply
//! data constants. Lean compares all ordinary types and bodies independently.
#[path = "support/checked.rs"]
mod checked;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn main() -> Result<()> {
    let paths: Vec<_> = std::env::args_os().skip(1).collect();
    let [path] = paths.as_slice() else {
        return Err("usage: traversal <proof.psi>".into());
    };
    println!("{}", checked::module(&std::fs::read(path)?, Some(5))?);
    Ok(())
}
