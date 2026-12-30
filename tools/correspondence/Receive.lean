import Lean

/-! Reconstruct a closed, single-definition Psi proof from the checked
receiver's module view. No source translation or pretty printer intervenes.
This fragment has one carrier universe and one Strict universe. -/
namespace Receive
open Lean

private partial def term (depth : Nat) (node : Json) : Except String Expr := do
  match node with
  | .arr #[.str "type", level] =>
    unless (← level.getNat?) == 0 do throw "expected carrier universe zero"
    return mkSort (.succ (.param `u))
  | .arr #[.str "strict", level] =>
    unless (← level.getNat?) == 1 do throw "expected Strict universe one"
    return mkSort .zero
  | .arr #[.str "var", index] =>
    let i ← index.getNat?
    unless i < depth do throw "unbound variable"
    return mkBVar i
  | .arr #[.str "apply", fn, arg] =>
    return mkApp (← term depth fn) (← term depth arg)
  | .arr #[.str "pi", dom, body] =>
    return mkForall .anonymous .default (← term depth dom) (← term (depth + 1) body)
  | .arr #[.str "lambda", dom, body] =>
    return mkLambda .anonymous .default (← term depth dom) (← term (depth + 1) body)
  | _ => throw "unexpected receiver term"

def decode (input : String) : Except String (Expr × Expr) := do
  let .arr #[row] ← Json.parse input | throw "expected exactly one declaration"
  unless (← (← row.getObjVal? "levels").getNat?) == 2 do throw "expected two universes"
  let type ← term 0 (← row.getObjVal? "type")
  let value ← term 0 (← row.getObjVal? "body")
  unless type.hasLevelParam && value.hasLevelParam do throw "missing carrier universe"
  unless (type.find? (· == mkSort .zero)).isSome do throw "missing Strict universe"
  return (type, value)

def declare (name : Name) (input : String) : CoreM Unit := do
  let .ok (type, value) := decode input | throwError "invalid receiver proof"
  addDecl (.defnDecl { name, type, value, levelParams := [`u], hints := .regular 1, safety := .safe })

end Receive
