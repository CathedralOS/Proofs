import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

/- The two coefficients of the width comparison in differential-geometry
   260d78bde1734eea2c25ed8b015c254d680f481f,
   Geometry/Flow/RicciFlow/Extinction/Families/Width/Defs.lean:21–31. -/
namespace Poincare.Width.Minmax.Affine
open Set MeasureTheory
open scoped Topology
noncomputable section

def factor (ρ : ℝ → ℝ) (t s : ℝ) : ℝ := Real.exp (∫ r in t..s, ρ r)

def linear (ρ : ℝ → ℝ) (t s : ℝ) : ℝ := (factor ρ t s)⁻¹

def offset (ρ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  -2 * Real.pi * linear ρ t s * ∫ r in t..s, factor ρ t r

theorem apply_eq (ρ : ℝ → ℝ) (t s z : ℝ) :
    linear ρ t s * z + offset ρ t s =
      (factor ρ t s)⁻¹ * (z - 2 * Real.pi * ∫ r in t..s, factor ρ t r) := by
  unfold offset linear
  ring

theorem positive (ρ : ℝ → ℝ) (t s : ℝ) : 0 < linear ρ t s :=
  inv_pos.mpr (Real.exp_pos _)

theorem factor_start (ρ : ℝ → ℝ) (t : ℝ) : factor ρ t t = 1 := by
  simp [factor]

variable {ρ : ℝ → ℝ} {t T s : ℝ}

/-- One-sided at either endpoint, with no assumptions beyond the slab. -/
theorem primitive (cont : ContinuousOn ρ (Icc t T)) (hs : s ∈ Icc t T) :
    HasDerivWithinAt (fun y => ∫ r in t..y, ρ r) (ρ s) (Icc t T) s := by
  have integrable : IntervalIntegrable ρ volume t s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.1]
    exact cont.mono (Icc_subset_Icc le_rfl hs.2)
  have := Fact.mk hs
  exact intervalIntegral.integral_hasDerivWithinAt_right (t := Icc t T) integrable
    (cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (cont s hs)

theorem factor_derivative (cont : ContinuousOn ρ (Icc t T)) (hs : s ∈ Icc t T) :
    HasDerivWithinAt (factor ρ t) (factor ρ t s * ρ s) (Icc t T) s :=
  (primitive cont hs).exp

theorem linear_derivative (cont : ContinuousOn ρ (Icc t T)) (hs : s ∈ Icc t T) :
    HasDerivWithinAt (linear ρ t) (-ρ s * linear ρ t s) (Icc t T) s := by
  have nz : factor ρ t s ≠ 0 := (Real.exp_pos _).ne'
  refine ((factor_derivative cont hs).inv nz).congr_deriv ?_
  unfold linear
  field_simp

theorem offset_derivative (cont : ContinuousOn ρ (Icc t T)) (hs : s ∈ Icc t T) :
    HasDerivWithinAt (offset ρ t) (-2 * Real.pi - ρ s * offset ρ t s) (Icc t T) s := by
  have continuous : ContinuousOn (factor ρ t) (Icc t T) :=
    fun _ hx => (factor_derivative cont hx).continuousWithinAt
  have cancel : linear ρ t s * factor ρ t s = 1 :=
    inv_mul_cancel₀ (Real.exp_pos _).ne'
  refine (((linear_derivative cont hs).const_mul (-2 * Real.pi)).mul
      (primitive continuous hs)).congr_deriv ?_
  unfold offset
  linear_combination -2 * Real.pi * cancel

theorem coefficients (ht : t < T) (cont : ContinuousOn ρ (Icc t T)) :
    linear ρ t t = 1 ∧ offset ρ t t = 0 ∧
    HasDerivWithinAt (linear ρ t) (-(ρ t)) (Ioi t) t ∧
    HasDerivWithinAt (offset ρ t) (-2 * Real.pi) (Ioi t) t := by
  have unit : linear ρ t t = 1 := by simp [linear, factor_start]
  have zero : offset ρ t t = 0 := by simp [offset]
  have near : Icc t T ∈ 𝓝[>] t := Filter.mem_of_superset (Ioo_mem_nhdsGT ht) Ioo_subset_Icc_self
  have start : t ∈ Icc t T := ⟨le_rfl, ht.le⟩
  refine ⟨unit, zero, ?_, ?_⟩
  · simpa only [unit, mul_one] using (linear_derivative cont start).mono_of_mem_nhdsWithin near
  · simpa only [zero, mul_zero, sub_zero] using
      (offset_derivative cont start).mono_of_mem_nhdsWithin near

/-- Changing just the initial scalar leaves the integrals untouched
    but invalidates the proposed derivative at the initial point. -/
theorem endpoint_control :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ioi 0) ∧
      ¬ HasDerivWithinAt (linear f 0) (-(f 0)) (Ioi 0) 0 := by
  let f := fun r : ℝ => if r = 0 then (1 : ℝ) else 0
  have vanishes : EqOn f (fun _ => 0) (Ioi 0) := fun r hr =>
    ite_eq_right (ne_of_gt (show 0 < r from hr))
  refine ⟨f, continuousOn_const.congr vanishes, fun wrong => ?_⟩
  have right : HasDerivWithinAt (linear f 0) 0 (Ioi 0) 0 := by
    refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr ?_ ?_
    · intro r hr
      have h : (∫ u in (0:ℝ)..r, f u) = ∫ _ in (0:ℝ)..r, (0:ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le (le_of_lt hr)
          (fun _ hu => vanishes hu.1)
      simp [linear, factor, h]
    · simp [linear, factor_start]
  have bad := (wrong.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
    (right.derivWithin (uniqueDiffWithinAt_Ioi 0))
  norm_num [f] at bad

end
end Poincare.Width.Minmax.Affine

namespace Poincare.Width.Minmax.Affine

open Lean in
run_cmd do
  for n in [``coefficients, ``apply_eq, ``positive, ``endpoint_control] do
    unless (← collectAxioms n).all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axiom in {n}"
  for (src, dst) in [
      (``coefficients, ``linear_derivative), (``coefficients, ``offset_derivative),
      (``offset_derivative, ``primitive), (``offset_derivative, ``linear_derivative),
      (``linear_derivative, ``factor_derivative), (``factor_derivative, ``primitive),
      (``primitive, ``intervalIntegral.integral_hasDerivWithinAt_right)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"

end Poincare.Width.Minmax.Affine
