import FrameTower
import FalseLiftSplit

namespace Inequality.Adic.Metrics.Tower
open Lean Comparison

/- Check proof dependencies all the way to the recovered Omega proof.
A bound obtained through the older energy slot would lose the improved
coefficient even if the final statement had the expected shape. -/
run_cmd do
  for (src, dst) in [
      (``Frames.volume_height, ``Frames.lifts), (``Frames.volume_height, ``Frames.cost),
      (``Frames.volume_height, ``Ratios.Lifts.volume), (``Frames.lifts, ``Rallis.volume),
      (``Frames.lifts, ``GluedOperators.height), (``GluedOperators.height, ``frame_budget),
      (``frame_budget, ``residual_rank), (``GluedOperators.height, ``GluedOperators.tight),
      (``GluedOperators.height, ``Ratios.Compression.height),
      (``GluedOperators.tight, ``Hecke.Exchanges.height), (``GluedOperators.tight, ``Frame.energyAt),
      (``GluedOperators.tight, ``Projection.clearing), (``Projection.clearing, ``LocalFrame.keep),
      (``Frame.energyAt, ``Frame.short), (``Frame.energyAt, ``Split.contract),
      (``Split.contract, ``Split.perpendicular), (``Split.perpendicular, ``Transported.orthogonal_sum)] do
    let env ← getEnv
    let mut pending := #[src]
    let mut seen : NameSet := {}
    while let some current := pending.back? do
      pending := pending.pop
      if seen.contains current then continue
      seen := seen.insert current
      if current == dst then break
      -- Lean may extract a proof field into an auxiliary theorem.
      if env.getModuleIdxFor? current != env.getModuleIdxFor? src then continue
      let some body := (← getConstInfo current).value? (allowOpaque := true) | continue
      pending := pending ++ body.getUsedConstants
    unless seen.contains dst do throwError "{src} lost {dst}"
  unless (← collectAxioms ``Frames.volume_height) == #[``propext, ``Classical.choice, ``Quot.sound] do
    throwError "Unexpected assumptions in the determinant ratio"
  logInfo "Verified frame costs through the ordered product and saved Omega orthogonality"

end Inequality.Adic.Metrics.Tower
