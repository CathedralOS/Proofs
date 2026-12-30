import Lean

namespace ReadProof
open Lean Meta

/-- Encode bound variables by telescope position, including implicit arguments.
    Only the types of lifted lambdas need head reduction (e.g. set membership). -/
private partial def term (vars : Array Expr) (expr : Expr) : MetaM Json := do
  let e := expr.consumeMData
  match e with
  | .fvar _ =>
    let some i := vars.idxOf? e | throwError "unknown free variable"
    return Json.mkObj [("var", toJson i)]
  | .const name _ => return Json.mkObj [("const", toJson name.toString)]
  | .proj structureName 0 base =>
    -- The pinned Mathlib wraps the membership predicate in a one-field Set.
    unless structureName == `Set do throwError "unsupported projection {e}"
    term vars base
  | .app .. =>
    let head ← term vars e.getAppFn
    let args ← e.getAppArgs.mapM (term vars)
    return Json.mkObj [("fn", head), ("args", toJson args)]
  | .letE name type value body _ =>
    let rhs ← term vars value
    withLocalDeclD name type fun x => do
      let result ← term (vars.push x) (body.instantiate1 x)
      return Json.mkObj [("let", rhs), ("body", result)]
  | .lam name type body bi =>
    let domain ← term vars (← whnf type)
    withLocalDecl name bi type fun x => do
      let scope := vars.push x
      let b := body.instantiate1 x
      let codomain ← term scope (← whnf (← inferType b))
      let result ← term scope b
      return Json.mkObj [("domain", domain), ("result", codomain), ("body", result)]
  | _ => throwError "unsupported proof expression {e}"

private def checkedBody (name : Name) (arity : Nat) (value : Expr) : MetaM Json := do
  let axioms ← collectAxioms name
  unless axioms.isEmpty do throwError "expected axiom-free proof of {name}, found {axioms}"
  lambdaBoundedTelescope value arity fun vars body => do
    unless vars.size == arity do throwError "expected {arity} leading lambdas in {name}"
    term vars body

def theoremBody (name : Name) (arity : Nat) : MetaM Json := do
  let .thmInfo info ← getConstInfo name | throwError "expected theorem {name}"
  checkedBody name arity info.value

def extract (name : Name) (arity : Nat) : MetaM Unit := do
  let tree ← theoremBody name arity
  IO.println s!"proof-term {name} {tree.compress}"

/-- A data-valued helper may appear in both a theorem's statement and proof. -/
def valueBody (name : Name) (arity : Nat) : MetaM Json := do
  let .defnInfo info ← getConstInfo name | throwError "expected definition {name}"
  unless info.safety == .safe do throwError "expected safe definition {name}"
  checkedBody name arity info.value

def extractValue (name : Name) (arity : Nat) : MetaM Unit := do
  let tree ← valueBody name arity
  IO.println s!"proof-term {name} {tree.compress}"

end ReadProof
