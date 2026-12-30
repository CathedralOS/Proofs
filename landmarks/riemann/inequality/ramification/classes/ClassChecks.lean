import FromLevelClasses
import LocalCost
import Lean.Util.CollectAxioms

namespace Inequality.Ramification.ClassChecks
open Lean ShortChecks

-- Every project module in this replay has a one-component module name.
-- Require agreement with the explicit module boundary on the prior proof.
private def modules : Elab.Command.CommandElabM (Array Name) := do
  return (← getEnv).header.moduleNames.filter fun n =>
    n.isAtomic && !([`Lean, `Mathlib, `Std, `Init, `Batteries].contains n)

private def check (goal premise cost : Name) (concrete : Bool)
    (steps : Array Name) : Elab.Command.CommandElabM Json := do
  let base ← getConstInfo ``Criterion.fromResidues
  let info ← getConstInfo goal
  let expected := base.type.replace fun e =>
    if !e.isAppOf ``Projection.ResidueEstimates then none
    else if !concrete then some (mkApp (mkConst premise) e.appArg!)
    else if e.appArg!.isAppOf ``Quadratic.fields then
      some (mkApp (mkConst premise) e.appArg!.appArg!)
    else none
  unless expected != base.type && info.type == expected && info.levelParams.isEmpty do
    throwError "Changed premise or conclusions for {goal}"
  for name in [goal, cost, ``Reduction.free, ``Levels.evaluate, ``Reduction.coordinates] do
    let axioms ← collectAxioms name
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axioms}"
  let extra := #[``Transported.move_left, ``Transported.move_right, ``Transported.unique_left]
  for name in extra do
    unless (← collectAxioms name).isEmpty do throwError "Unexpected axiom in {name}"
  let localNames ← modules
  let (used, _, _) ← follow goal false localNames
  for name in steps ++ extra ++ #[``AtFields.residue, ``Residues.equations, ``Residues.injective,
      ``Reduction.free, ``Reduction.coordinates, ``Reduction.congruent, ``Reduction.onForms,
      ``Levels.evaluate, ``Levels.extend, ``Levels.reflect, ``Levels.unique, ``finitePoints,
      ``Criterion.fromResidues] do
    unless used.contains name do throwError "No body path from {goal} to {name}"
  let report ← IO.ofExcept (← IO.ofExcept <| Json.parse (include_str "routes.json")).getArr?
  let some baseline := report.find? (fun row => row.getObjValD "root" == Json.str "Criterion.fromResidues")
    | throwError "Missing residue route"
  let previous ← measure ``Criterion.fromResidues localNames
  for key in ["local_type_nodes", "local_body_nodes", "reachable_local_declarations", "saved_omega"] do
    unless previous.getObjValD key == baseline.getObjValD key do
      throwError "Different local boundary at {key}"
  let saved ← IO.ofExcept <| previous.getObjValAs? (Array String) "saved_omega"
  let result ← measure goal localNames
  let all := (saved ++ extra.map Name.toString).qsortOrd
  unless result.getObjValD "saved_omega" == toJson all do throwError "Changed saved proof set"
  logInfo m!"Verified {all.size} saved Omega definitions in {goal}"
  let axioms := (← collectAxioms goal).map Name.toString
  return result.setObjVal! "premise" (toJson premise.toString)
    |>.setObjVal! "axioms" (toJson axioms.qsortOrd)

run_cmd do
  let general ← check ``Criterion.fromClasses ``Projection.ClassEstimates ``Projection.classCost false #[]
  let actual ← check ``Criterion.fromLevelClasses ``Projection.LevelEstimates ``Projection.levelCost true
    #[``Criterion.fromClasses, ``Quadratic.Level.card, ``Quadratic.Level.count, ``Quadratic.Level.aboveLevel]
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "Missing output directory"
  IO.FS.writeFile (dir / "classes.json") ((toJson #[general, actual]).pretty ++ "\n")

end Inequality.Ramification.ClassChecks
