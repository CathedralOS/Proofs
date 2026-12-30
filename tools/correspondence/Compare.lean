import Lean

namespace Compare
open Lean Meta

/-- Compare syntax, including the two binder domains. Proof irrelevance would
    hide a changed argument in a test based on definitional equality. -/
private partial def same (names : List (Name × Name)) (a b : Expr) : Bool :=
  match a.consumeMData, b.consumeMData with
  | .sort u, .sort v => u == v
  | .bvar i, .bvar j => i == j
  | .const c us, .const d vs => names.lookup c == some d && us == vs
  | .app f x, .app g y => same names f g && same names x y
  | .lam _ x t i, .lam _ y s j
  | .forallE _ x t i, .forallE _ y s j => i == j && same names x y && same names t s
  | _, _ => false

def check (pairs : List (Name × Name)) (normalize : Expr → MetaM Expr := pure)
    (shared : List Name := []) : MetaM Unit := do
  let mut earlier := shared.map fun name => (name, name)
  for (saved, source) in pairs do
    let a ← getConstInfo saved
    let b ← getConstInfo source
    let some left := a.value? (allowOpaque := true) | throwError "missing saved body"
    let some right := b.value? (allowOpaque := true) | throwError "missing source body"
    for n in [saved, source] do
      unless (← collectAxioms n).isEmpty do throwError "unexpected axiom in {n}"
    let rename := fun (e : Expr) =>
      e.instantiateLevelParams a.levelParams (b.levelParams.map Level.param)
    unless a.levelParams.length == b.levelParams.length && same earlier (rename a.type) b.type do
      throwError "different compiled type for {source}"
    unless same earlier (rename left) (← normalize right) do
      throwError "different compiled proof body for {source}"
    earlier := (saved, source) :: earlier
    IO.println s!"matched {saved} with {source}"

end Compare
