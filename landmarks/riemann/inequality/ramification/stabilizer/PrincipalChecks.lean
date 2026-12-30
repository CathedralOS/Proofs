import FromPrincipal
import LocalCost
import Lean.Util.CollectAxioms

namespace Inequality.Ramification.PrincipalChecks
open Lean ShortChecks

run_cmd do
  let goal := ``Criterion.fromPrincipal
  let premise := ``Projection.PrincipalEstimates
  let base ← getConstInfo ``Criterion.fromLevelClasses
  let info ← getConstInfo goal
  let expected := base.type.replace fun e =>
    if e.isConstOf ``Projection.LevelEstimates then some (mkConst premise) else none
  unless expected != base.type && info.type == expected && info.levelParams.isEmpty do
    throwError "Changed premise or conclusions for {goal}"
  let extra := #[``Transported.conjugate_gap, ``Transported.small_multiple,
    ``Transported.norm_coordinate, ``Transported.cross_fraction]
  for name in extra do
    unless (← collectAxioms name).isEmpty do throwError "Unexpected axiom in {name}"
  let steps := #[``Trace.rigid, ``Trace.bound, ``Trace.contract, ``Trace.identity_of_multiple,
    ``Principal.free, ``Quadratic.Level.large, ``Scaling.reduction, ``Quadratic.Level.reduce_kernel,
    ``Quadratic.Level.residueUnits, ``Quadratic.Level.lift_fraction, ``Quadratic.Level.toResidues_surjective,
    ``PrincipalInputs.atFields, ``Criterion.fromLevelClasses]
  for name in steps ++ #[goal, ``Projection.principalCost] do
    let axioms ← collectAxioms name
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axioms}"
  let modules := (← getEnv).header.moduleNames.filter fun n =>
    n.isAtomic && !([`Lean, `Mathlib, `Std, `Init, `Batteries].contains n)
  let (used, _, _) ← follow goal false modules
  for name in extra ++ steps do
    unless used.contains name do throwError "No body path from {goal} to {name}"
  let report ← IO.ofExcept (← IO.ofExcept <| Json.parse (include_str "classes.json")).getArr?
  let some baseline := report.find? (fun row => row.getObjValD "root" == Json.str "Criterion.fromLevelClasses")
    | throwError "Missing class route"
  let previous ← measure ``Criterion.fromLevelClasses modules
  for key in ["local_type_nodes", "local_body_nodes", "reachable_local_declarations", "saved_omega"] do
    unless previous.getObjValD key == baseline.getObjValD key do
      throwError "Different local boundary at {key}"
  let saved ← IO.ofExcept <| previous.getObjValAs? (Array String) "saved_omega"
  let result ← measure goal modules
  let all := (saved ++ extra.map Name.toString).qsortOrd
  unless result.getObjValD "saved_omega" == toJson all do throwError "Changed saved proof set"
  logInfo m!"Verified {all.size} saved Omega definitions in {goal}"
  let axioms := (← collectAxioms goal).map Name.toString
  let output := result.setObjVal! "premise" (toJson premise.toString)
    |>.setObjVal! "axioms" (toJson axioms.qsortOrd)
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "Missing output directory"
  IO.FS.writeFile (dir / "principal.json") (output.pretty ++ "\n")

end Inequality.Ramification.PrincipalChecks
