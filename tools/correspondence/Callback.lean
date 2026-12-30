import Lift

namespace Lift
open Lean Meta

/-- Split a proof ending in `consume (fun x hx => ...)` into a closed
helper and a caller. The callback may have any positive number of
dependent binders. Its environment consists of the theorem's parameters
preceding the final consumer. The kernel checks both fresh declarations. -/
def splitCallback (source helper caller : Name) : MetaM Unit := do
  let .thmInfo original ← getConstInfo source | throwError "expected theorem {source}"
  unless (← collectAxioms source).isEmpty do throwError "unexpected axiom in {source}"
  let arity ← forallTelescope original.type fun xs _ => pure xs.size
  lambdaBoundedTelescope original.value arity fun xs body => do
    let .app fn value := body.consumeMData | throwError "expected a final application"
    unless xs.size == arity && xs.back? == some fn.consumeMData && value.consumeMData.isLambda do
      throwError "expected a lambda passed to the final parameter"
    let captured := xs.pop
    let closed ← mkLambdaFVars captured value
    if closed.hasFVar then throwError "callback captures its consumer"
    let type ← inferType closed
    let call := mkAppN (mkConst helper (original.levelParams.map Level.param)) captured
    let result ← mkLambdaFVars xs (mkApp fn call)
    addDecl (.thmDecl {original with name := helper, type, value := closed})
    addDecl (.thmDecl {original with name := caller, value := result})

end Lift
