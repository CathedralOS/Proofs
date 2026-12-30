-- Append to Compare.lean. This check goes all the way back to handwritten Lean.
namespace Compare
open Lean Meta

/-- Substitute local definitions and forget how the elaborator inferred
arguments. The resulting applications still contain every implicit argument. -/
private partial def explicit (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ rhs body _ => explicit (body.instantiate1 rhs)
  | .lam n ty body _ => .lam n (explicit ty) (explicit body) .default
  | .forallE n ty body _ => .forallE n (explicit ty) (explicit body) .default
  | .app f x => .app (explicit f) (explicit x)
  | other => other

def authored (pairs : List (Name × Name)) : MetaM Unit := do
  let mut earlier := []
  for (saved, source) in pairs do
    let a ← getConstInfo saved
    let b ← getConstInfo source
    let some left := a.value? (allowOpaque := true) | throwError "missing saved body"
    let some right := b.value? (allowOpaque := true) | throwError "missing source body"
    let rename := fun (e : Expr) =>
      e.instantiateLevelParams a.levelParams (b.levelParams.map Level.param)
    unless a.levelParams.length == b.levelParams.length && same earlier (rename a.type) (explicit b.type) do
      throwError "different handwritten type for {source}"
    unless same earlier (rename left) (explicit right) do
      throwError "different handwritten proof body for {source}"
    earlier := (saved, source) :: earlier
    IO.println s!"matched {saved} with {source}"

end Compare
