import Speed

namespace Poincare.Radial
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable (v : Speed)

theorem strict : StrictMono (adjust v) := strictMono_of_deriv_pos (increasing v)

theorem onto : Function.Surjective (adjust v) := by
  intro y
  let a := min 0 y
  let b := max 1 ((y - 1) / (3 * v.val / 4) + 1)
  have lo : a ≤ 0 := min_le_left _ _
  have hi : 1 ≤ b := le_max_left _ _
  have h : y ∈ Icc (adjust v a) (adjust v b) := by
    rw [center v _ (by linarith), end_formula v _ (by linarith)]
    refine ⟨min_le_right _ _, ?_⟩
    have j : (y - 1) / (3 * v.val / 4) + 1 ≤ b := le_max_right _ _
    have k := (div_le_iff₀ (show 0 < 3 * v.val / 4 by linarith [v.property.1])).mp
      (show (y - 1) / (3 * v.val / 4) ≤ b - 1 by linarith)
    linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show a ≤ b by linarith)
    (smooth v).continuous.continuousOn h
  exact ⟨t, ht⟩

noncomputable def line : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (adjust v) (strict v) (onto v)).toHomeomorph

theorem inverse_smooth : ContDiff ℝ ∞ (line v).symm :=
  (line v).contDiff_symm_deriv (f' := deriv (adjust v)) (fun x => (increasing v x).ne')
    (fun x => ((smooth v).differentiable (by simp) x).hasDerivAt) (smooth v)

noncomputable def profile : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
  ⟨(line v).toEquiv, (smooth v).contMDiff, (inverse_smooth v).contMDiff⟩

theorem low : adjust v (1 / 4) = 1 / 4 := center v _ (by norm_num)
theorem high : adjust v 1 = 1 := by rw [end_formula _ _ (by norm_num)]; ring

noncomputable def move (r : Radius) : Radius :=
  ⟨adjust v r, by
    exact ⟨(low v).symm.trans_le ((strict v).monotone r.property.1),
      ((strict v).monotone r.property.2).trans_eq (high v)⟩⟩

noncomputable def back (r : Radius) : Radius :=
  ⟨(line v).symm r, by
    constructor
    · apply (strict v).le_iff_le.mp
      exact (low v).trans_le (r.property.1.trans_eq ((line v).apply_symm_apply _).symm)
    apply (strict v).le_iff_le.mp
    exact ((line v).apply_symm_apply _).trans_le (r.property.2.trans_eq (high v).symm)⟩

noncomputable def changeRadius : Radius ≃ₜ Radius where
  toFun := move v
  invFun := back v
  left_inv _ := Subtype.ext ((line v).symm_apply_apply _)
  right_inv _ := Subtype.ext ((line v).apply_symm_apply _)
  continuous_toFun := ((line v).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((line v).symm.continuous.comp continuous_subtype_val).subtype_mk _

end Poincare.Radial
