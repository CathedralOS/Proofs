import ScalarReaction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace Poincare.Width.Scalar
open Set Filter
open scoped Topology
noncomputable section

/-- A second-order limit at a zero with vanishing first derivative.
    Cauchy's mean value theorem compares g and the square function. -/
theorem quadratic_limit {g dg : ℝ → ℝ} {d : ℝ} (zero : g 0 = 0) (flat : dg 0 = 0)
    (near : ∀ᶠ x in 𝓝 0, HasDerivAt g (dg x) x) (second : HasDerivAt dg (2*d) 0) :
    Tendsto (fun h => g h / h^2) (𝓝[>] 0) (𝓝 d) := by
  have ratio : Tendsto (fun x => dg x / (2 * x)) (𝓝[>] 0) (𝓝 d) := by
    have slope := (hasDerivAt_iff_tendsto_slope_left_right.mp second).2
    have lim := slope.div_const 2
    rw [show 2 * d / 2 = d by ring] at lim
    refine lim.congr fun x => ?_
    rw [slope_def_field, flat, sub_zero, sub_zero, div_div, mul_comm]
  obtain ⟨a, b, hab, diff⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  refine tendsto_def.mpr fun s hs => ?_
  obtain ⟨δ, hδ, inside⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ratio hs)
  filter_upwards [Ioo_mem_nhdsGT hab.2, Ioo_mem_nhdsGT (show 0 < δ from hδ)] with h hh hδ'
  have deriv (x : ℝ) (hx : x ∈ Icc 0 h) : HasDerivAt g (dg x) x :=
    diff ⟨hab.1.trans_le hx.1, hx.2.trans_lt hh.2⟩
  have square (x : ℝ) : HasDerivAt (fun y => y^2) (2 * x) x := by
    simpa [pow_two, two_mul] using! (hasDerivAt_id' x).mul (hasDerivAt_id' x)
  obtain ⟨x, hx, eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g dg hh.1
    (fun z hz => (deriv z hz).continuousAt.continuousWithinAt)
    (fun z hz => deriv z (Ioo_subset_Icc_self hz))
    (fun y => y^2) (fun y => 2 * y)
    (fun z _ => (square z).continuousAt.continuousWithinAt) (fun z _ => square z)
  have same : g h / h^2 = dg x / (2 * x) := by
    rw [div_eq_div_iff (pow_ne_zero _ hh.1.ne') (mul_ne_zero (by norm_num) hx.1.ne')]
    simp only [zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at eq
    exact eq.symm.trans (mul_comm _ _)
  change g h / h^2 ∈ s
  rw [same]
  exact inside ⟨hx.1, hx.2.trans hδ'.2⟩

theorem symmetric_limit {f : ℝ → ℝ} (smooth : ContDiffAt ℝ 2 f 0) :
    Tendsto (fun h => (f h + f (-h) - 2 * f 0) / h^2)
      (𝓝[>] 0) (𝓝 (iteratedDeriv 2 f 0)) := by
  have diff : ∀ᶠ x in 𝓝 0, HasDerivAt f (deriv f x) x :=
    (smooth.eventually (by simp)).mono fun _ h => (h.differentiableAt (by simp)).hasDerivAt
  have neg : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).neg
  have first : ContDiffAt ℝ 1 (deriv f) 0 := smooth.derivWithin (by norm_num)
  have second : HasDerivAt (deriv f) (iteratedDeriv 2 f 0) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact first.differentiableAt_one.hasDerivAt
  refine quadratic_limit (g := fun x => f x + f (-x) - 2 * f 0)
    (dg := fun x => deriv f x - deriv f (-x)) (by simp; ring) (by simp) ?_ ?_
  · filter_upwards [diff, neg.eventually diff] with x hx hy
    have chain : HasDerivAt (fun y => f (-y)) (deriv f (-x) * -1) x :=
      hy.comp x (hasDerivAt_id' x).neg
    exact ((hx.add chain).sub_const (2 * f 0)).congr_deriv (by ring)
  · have chain : HasDerivAt (fun x => deriv f (-x)) (iteratedDeriv 2 f 0 * -1) 0 :=
      second.comp_of_eq 0 (hasDerivAt_id' (0 : ℝ)).neg (by simp)
    exact (second.sub chain).congr_deriv (by ring)

variable {X : Type*} {F : ℝ → X → ℝ} {t : ℝ} {x : X}

/-- Scalar evolution with the spatial Laplacian expressed as the sum of
    ordinary iterated derivatives in three directions. -/
def ClassicalEquationAt (F : ℝ → X → ℝ) (t : ℝ) (x : X) : Prop :=
  ∃ (rate : ℝ) (ric : Fin 3 → Fin 3 → ℝ) (curve : Fin 3 → ℝ → X),
    HasDerivWithinAt (fun s => F s x) rate (Iic t) t ∧
    F t x = ∑ i, ric i i ∧
    (∀ i, curve i 0 = x ∧ ContDiffAt ℝ 2 (fun h => F t (curve i h)) 0) ∧
    rate = (∑ i, iteratedDeriv 2 (fun h => F t (curve i h)) 0) +
      2 * ∑ i, ∑ j, (ric i j)^2

theorem ClassicalEquationAt.equation (input : ClassicalEquationAt F t x) : EquationAt F t x := by
  obtain ⟨rate, ric, curve, time, trace, curves, law⟩ := input
  refine ⟨rate, ric, curve, fun i => iteratedDeriv 2 (fun h => F t (curve i h)) 0,
    time, trace, fun i => ⟨(curves i).1, ?_⟩, law⟩
  simpa only [(curves i).1] using symmetric_limit (curves i).2

theorem ClassicalEquationAt.minimum (input : ClassicalEquationAt F t x) : AtMinimum F t x :=
  input.equation.minimum

/-- A function flat on the right has a right derivative of zero.
    Its symmetric second difference can still diverge. -/
theorem right_derivative_insufficient :
    ∃ f : ℝ → ℝ, HasDerivWithinAt f 0 (Ici 0) 0 ∧
    ¬ ∃ L : ℝ, Tendsto (fun h => (f h + f (-h) - 2 * f 0) / h^2) (𝓝[>] 0) (𝓝 L) := by
  let f : ℝ → ℝ := fun x => max (-x) 0
  refine ⟨f, ?_, ?_⟩
  · refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem ?_ (mem_Ici.mpr le_rfl)
    intro x hx
    exact max_eq_right (neg_nonpos.mpr hx)
  · rintro ⟨L, limit⟩
    have idlimit : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have prod := idlimit.mul limit
    rw [zero_mul] at prod
    have impossible : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      refine prod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h pos
      change 0 < h at pos
      simp only [f, neg_neg, neg_zero, max_self, max_eq_right (neg_nonpos.mpr pos.le),
        max_eq_left pos.le, mul_zero, sub_zero, zero_add]
      field_simp
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds impossible)

end
end Poincare.Width.Scalar

namespace Poincare.Width.Scalar

/-- info: 'Poincare.Width.Scalar.ClassicalEquationAt.minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ClassicalEquationAt.minimum

open Lean in
run_cmd do
  for n in [``quadratic_limit, ``symmetric_limit, ``right_derivative_insufficient] do
    unless (← collectAxioms n).all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axiom in {n}"
  for (src, dst) in [
      (``ClassicalEquationAt.minimum, ``ClassicalEquationAt.equation),
      (``ClassicalEquationAt.minimum, ``EquationAt.minimum),
      (``ClassicalEquationAt.equation, ``symmetric_limit),
      (``symmetric_limit, ``quadratic_limit),
      (``quadratic_limit, ``exists_ratio_hasDerivAt_eq_ratio_slope)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"

end Poincare.Width.Scalar
