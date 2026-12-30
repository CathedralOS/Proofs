-- This file is appended to Compare.lean only for the inlining experiment.
namespace Compare
open Lean Meta

/-- Unfold only the deleted declarations on the original side.
    Applying a lambda can expose a further application of an earlier helper. -/
partial def expand (removed : List Name) (e : Expr) : MetaM Expr := do
  match e.consumeMData with
  | .const name levels =>
    if !removed.contains name then return e
    let info ← getConstInfo name
    let some body := info.value? (allowOpaque := true) | throwError "No definition for {name}"
    expand removed (body.instantiateLevelParams info.levelParams levels)
  | .app fn arg =>
    let app := mkApp (← expand removed fn) (← expand removed arg)
    return app.headBeta
  | .lam name ty body bi => return .lam name ty (← expand removed body) bi
  | .bvar _ => return e
  | _ => throwError "Outside the supported proof fragment"

end Compare
