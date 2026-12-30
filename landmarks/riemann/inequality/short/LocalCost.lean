import Lean

namespace ShortChecks
open Lean

-- Match the local boundary and structural edges of tools/dependencies/Closure.lean.
-- Count a shared expression once within each type, value or recursor rule.
private def nodes (e : Expr) : IO Nat := do
  let count ← IO.mkRef 0
  e.forEach fun _ => count.modify (· + 1)
  count.get

private def localModules := #[`Background, `Positive, `Analytic, `Systems, `Model, `Averaging,
  `Stabilizers, `Field, `Tower, `Split, `Discriminant, `Realize, `Projectors, `Divisibility,
  `HeightBase, `Covolume, `Sharp, `Dimension, `Adic, `Models, `Realization, `Endpoint, `Products, `Charges,
  `Bounds, `FromRatios, `Normalize, `Scalar, `Scale, `Restriction, `Projection, `FromChain,
  `Price, `Selection, `Tuned, `Preimage, `Energy, `Reach, `Deficit, `Family, `AllowanceWeighted, `Weighted]

def follow (root : Name) (full : Bool) (extra : Array Name := #[]) :
    Elab.Command.CommandElabM (NameSet × Nat × Nat) := do
  let env ← getEnv
  let modules := localModules ++ extra
  let mut pending := #[root]
  let mut visited : NameSet := {}
  let mut types := 0
  let mut bodies := 0
  while let some name := pending.back? do
    pending := pending.pop
    if visited.contains name then continue
    let some i := env.getModuleIdxFor? name | continue
    unless modules.contains env.header.moduleNames[i.toNat]! do continue
    visited := visited.insert name
    let info ← getConstInfo name
    let mut values := (info.value? (allowOpaque := true)).toList
    let mut structureRefs := []
    match info with
    | .axiomInfo _ => throwError "Local axiom {name}"
    | .inductInfo ind => structureRefs := ind.all ++ ind.ctors
    | .ctorInfo c => structureRefs := [c.induct]
    | .recInfo r =>
      structureRefs := r.all ++ r.rules.map (·.ctor)
      values := r.rules.map (·.rhs)
    | _ => pure ()
    if full then
      types := types + (← nodes info.type)
      pending := pending ++ structureRefs.toArray ++ info.type.getUsedConstantsAsSet.toArray
    for value in values do
      if full then bodies := bodies + (← nodes value)
      pending := pending ++ value.getUsedConstantsAsSet.toArray
  return (visited, types, bodies)

def measure (root : Name) (extra : Array Name := #[]) : Elab.Command.CommandElabM Json := do
  let (full, types, bodies) ← follow root true extra
  let (path, _, _) ← follow root false extra
  let saved := path.toArray.filter (·.getPrefix == `Transported)
  return Json.mkObj [
    ("root", toJson root.toString), ("reachable_local_declarations", toJson full.toArray.size),
    ("local_type_nodes", toJson types), ("local_body_nodes", toJson bodies),
    ("saved_omega", toJson ((saved.map Name.toString).qsortOrd))]

end ShortChecks
