-- smoothing.py inserts the Omega proof and the PL gluing argument.
-- INSERT METRIC

namespace Poincare
variable {X : Type*} [PseudoMetricSpace X] {x y z : X} {r : ℝ}

theorem twice_lt {a b : ℝ} (h : a < b / 2) : a + a < b := by
  rw [← mul_two]
  exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h

theorem short_leg (short : dist x y < dist y z) :
    dist x z < dist y z + dist y z :=
  Transported.distance_lt_double X ℝ dist (· + ·) (· ≤ ·) (· < ·)
    (fun _ _ _ => lt_of_le_of_lt) (fun _ _ c => (add_lt_add_iff_right c).mpr)
    dist_triangle x y z short

theorem inverse_estimate (moved : dist x y < r / 2) (outside : r ≤ dist x z) :
    dist x z < dist y z + dist y z :=
  Transported.inverse_bound X ℝ dist (· + ·) (· ≤ ·) (· < ·)
    (fun _ _ _ => lt_of_le_of_lt) (fun _ _ _ => lt_of_lt_of_le)
    (fun _ _ c => (add_lt_add_iff_right c).mpr) (fun a _ _ => (add_lt_add_iff_left a).mp)
    dist_triangle x y z r (twice_lt moved) outside

-- Equality at half the clearance only gives a weak inverse estimate.
example : ¬ ∀ x y z : ℝ, dist x y ≤ dist x z / 2 →
    dist x z < dist y z + dist y z := by
  intro h
  have := h 0 1 2 (by norm_num [Real.dist_eq])
  norm_num [Real.dist_eq] at this
end Poincare

-- INSERT GLUING

namespace Poincare
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped Manifold ContDiff
universe u

theorem smoothing_of_PL (approximation : PLApproximation.{u} 3)
    (model : PLSmoothingModelCompact.{u} 3) : Smoothing.{u} := by
  intro M _ _ _ _
  exact exists_isManifold_of_plApproximation_of_plSmoothingCompact approximation
    (plSmoothingCompact_of_plSmoothingModelCompact model)

theorem from_PL (approximation : PLApproximation.{0} 3)
    (model : PLSmoothingModelCompact.{0} 3) (smooth : Smooth.{0}) : Problem.Target :=
  from_smooth (smoothing_of_PL approximation model) smooth

theorem from_PLManifold (approximation : PLApproximationManifold.{0} 3)
    (model : PLSmoothingModelCompact.{0} 3) (smooth : Smooth.{0}) : Problem.Target :=
  from_PL (plApproximation_of_plApproximationManifold approximation) model smooth

#print axioms Transported.distance_lt_double
#print axioms Transported.inverse_bound
#print axioms inverse_estimate
#print axioms smoothing_of_PL
#print axioms from_PL
#print axioms from_PLManifold
end Poincare

open Lean Poincare DifferentialGeometry.Topology.PiecewiseLinear in
run_cmd do
  let union := ``exists_atlasOn_union_of_plApproximation
  let metrizable := ``exists_atlasOn_union_of_plApproximation_of_metrizable
  let cover := ``exists_atlasOn_univ_of_plApproximation
  let atlas := ``exists_chartedSpace_hasGroupoid_plGroupoid_of_plApproximation
  let smooth := ``exists_isManifold_of_plApproximation_of_plSmoothingCompact
  for (src, dst) in [
      (``short_leg, ``Transported.distance_lt_double),
      (``inverse_estimate, ``Transported.inverse_bound),
      (union, ``short_leg), (union, ``inverse_estimate),
      (metrizable, union), (cover, metrizable), (atlas, cover), (smooth, atlas),
      (``smoothing_of_PL, smooth),
      (``smoothing_of_PL, ``plSmoothingCompact_of_plSmoothingModelCompact),
      (``from_PL, ``smoothing_of_PL), (``from_PL, ``from_smooth),
      (``from_PLManifold, ``from_PL),
      (``from_PLManifold, ``plApproximation_of_plApproximationManifold)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"
