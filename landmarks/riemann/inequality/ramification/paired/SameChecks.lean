import SameTower
import LocalCost
import Lean.Util.CollectAxioms

namespace Inequality.Ramification.Arithmetic
open Lean ShortChecks Divisibility.Minors Adic.Metrics

private def report (root premise : Name) (modules : Array Name) : Elab.Command.CommandElabM Json := do
  let axioms ← collectAxioms root
  unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
    throwError "Unexpected axioms in {root}: {axioms}"
  let result ← measure root modules
  let saved ← IO.ofExcept <| result.getObjValAs? (Array String) "saved_omega"
  for name in saved do
    unless (← collectAxioms name.toName).isEmpty do throwError "Unexpected axiom in {name}"
  logInfo m!"Verified {saved.size} saved Omega declarations in {root}"
  return result.setObjVal! "premise" (toJson premise.toString)
    |>.setObjVal! "axioms" (toJson (axioms.map Name.toString).qsortOrd)

run_cmd do
  let original := ``Criterion.fromTower
  let paired := ``Criterion.fromSelected
  let comparison := ``Criterion.sameTower
  let inputs := ``Projection.TowerBounds
  let selected := ``Projection.SelectedBounds
  let originalType := (← getConstInfo original).type
  let newType := originalType.replace fun e =>
    if e.isConstOf inputs then some (mkConst selected) else none
  unless newType != originalType && newType == (← getConstInfo paired).type &&
      originalType == (← getConstInfo comparison).type do
    throwError "Changed premise or conclusions"
  let modules := (← getEnv).header.moduleNames.filter fun n =>
    n.isAtomic && !([`Lean, `Mathlib, `Std, `Init, `Batteries].contains n)
  let (path, _, _) ← follow paired false modules
  for n in #[``Projection.pairCost, ``TwoTwists.cost, ``selectedCost,
      ``TowerPresentation.selectedCost, ``Adaptive.selectedCost, ``Adic.Estimates.selectedBounds,
      ``Adic.Pairing.selectedTwists, ``Transported.opposite_test, ``Tower.Auxiliary.pairTests,
      ``Tower.Auxiliary.membership, ``feasible, ``Transported.maximal_inverse, ``Transported.entry_bound,
      ``Rallis.volume, ``Criterion.fromArithmetic] do
    unless path.contains n do throwError "No body path from {paired} to {n}"
  for n in #[``exists_basis, ``Tower.intersection, ``Tower.localTests, ``Localize.divided_columns] do
    if path.contains n then throwError "Unexpected path to {n}"
  let (bridge, _, _) ← follow comparison false modules
  for n in #[paired, ``Projection.selectTower, ``Realized.choose, ``Localize.divided_columns,
      ``Tower.Auxiliary.restrict, ``Tower.Auxiliary.at_unit] do
    unless bridge.contains n do throwError "Missing comparison step {n}"
  for n in #[original, ``Criterion.fromMinors] do
    if bridge.contains n then throwError "Comparison uses old proof {n}"
  let baseline ← IO.ofExcept <| Json.parse (include_str "tower.json")
  unless (← report original inputs modules) == baseline do throwError "Different tower baseline"
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "Missing output directory"
  for (root, premise, file) in [(paired, selected, "two-twists.json"),
      (comparison, inputs, "same-tower.json")] do
    let result ← report root premise modules
    IO.FS.writeFile (dir / file) (result.pretty ++ "\n")

end Inequality.Ramification.Arithmetic
