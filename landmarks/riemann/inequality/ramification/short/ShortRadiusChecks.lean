import StandardFrames
import LocalCost
import Lean.Util.CollectAxioms

namespace Inequality.Ramification.Pairing
open Lean

/-- The dimension restriction in half_radius matters. If x = 1,
    dimension 2 gives diameter 2√5, which exceeds 3. -/
theorem one_coordinate :
    3 * (1 : ℝ) * 1 ^ 2 < 2 * (Real.sqrt (Covering.squares 2) / (1 / 1)) := by
  have lower : (2 : ℝ) < Real.sqrt (Covering.squares 2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num [Covering.squares_formula])
  norm_num
  linarith

run_cmd do
  let mods := (← getEnv).header.moduleNames.filter fun n =>
    n.isAtomic && !([`Lean, `Mathlib, `Std, `Init, `Batteries].contains n)
  let (used, _, _) ← ShortChecks.follow ``frames false mods
  for n in [``dual_bound, ``realize, ``self_dual, ``trace_test, ``short_bases, ``short_half,
      ``short_improved, ``real_frames, ``Covering.diameter_bound, ``diameter,
      ``dimension, ``Covering.half_radius,
      ``Covering.squares_formula, ``Covering.short_span, ``Covering.covering,
      ``Minimum.extract, ``field_span, ``extend_place, ``coordinate_le] do
    unless used.contains n do throwError "Missing dependency {n}"
  for n in [``one_coordinate, ``frames, ``improved_frames, ``field_span] do
    let axs ← collectAxioms n
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {n}: {axs}"
  logInfo "Verified short frames at the improved and standard radii"

end Inequality.Ramification.Pairing
