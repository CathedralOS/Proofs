import ResidueChecks
import LocalCost
import Lean.Util.CollectAxioms

namespace Inequality.Ramification.Routes
open Lean ShortChecks

private def modules := #[
  `Compression, `Allowance, `SingleLift, `IntegralEigen, `ComparisonMaps,
  `ComparisonBounds, `FromComparison, `HeightCost, `Recover, `TestPairs, `MainRatio,
  `Exchange, `HeckeSystem, `FromHecke, `VariableWeight, `AdaptiveFamily, `AdaptiveCost,
  `Adaptive, `ReceiveOrbit, `Orbit, `Differences, `Level, `Cut, `RealizeCut, `FromOrbits,
  `FreePoints, `Scalars, `FromPoints, `Residues, `FromResidues]

-- Use an exact syntactic substitution at the premise, keeping the
-- quantified cutoff and all five conclusions fixed.
private def route (goal premise : Name) : Elab.Command.CommandElabM Json := do
  let old ← getConstInfo ``Criterion.fromHecke
  let target ← getConstInfo goal
  let expected := old.type.replace fun e =>
    if e.isConstOf ``Projection.HeckeEstimates then some (mkConst premise) else none
  unless target.type == expected && target.levelParams.isEmpty do
    throwError "Unexpected statement for {goal}"
  let axioms ← collectAxioms goal
  unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
    throwError "Unexpected axioms for {goal}"
  let result ← measure goal modules
  return result.setObjVal! "premise" (toJson premise.toString)
    |>.setObjVal! "axioms" (toJson ((axioms.map Name.toString).qsortOrd))

run_cmd do
  let prior ← IO.ofExcept (← IO.ofExcept <| Json.parse (include_str "chain.json")).getArr?
  unless prior.back? == some (← measure ``Criterion.fromWeighted modules) do
    throwError "Extended module list disagrees with the shared weighted baseline"
  let routes := #[
    ← route ``Criterion.fromComparison ``Projection.ComparisonEstimates,
    ← route ``Criterion.fromHeightCost ``Projection.ComparisonEstimates,
    ← route ``Criterion.fromHecke ``Projection.HeckeEstimates,
    ← route ``Criterion.fromAdaptive ``Projection.HeckeEstimates,
    ← route ``Criterion.fromOrbits ``Projection.OrbitEstimates,
    ← route ``Criterion.fromPoints ``Projection.PointEstimates,
    ← route ``Criterion.fromResidues ``Projection.ResidueEstimates]
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "No output directory"
  IO.FS.writeFile (dir / "routes.json") ((toJson routes).pretty ++ "\n")

end Inequality.Ramification.Routes
