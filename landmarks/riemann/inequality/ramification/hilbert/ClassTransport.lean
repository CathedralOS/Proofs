import ClassNorm

noncomputable section
namespace Inequality.Ramification.Reduction
open Module Levels

variable {H Z G : Type} [Group H] [Group Z] [CommGroup G] {L : Levels H}
  (R : Reduction L Z G) {n : ℕ} (ρ : Representation ℂ L.rational (Vec n))
  [Fintype L.Points]

omit [Fintype L.Points] in
theorem mass_shift (h : L.PreservesMass ρ) (u : G) (v : L.Hilbert n) (c : L.Points) :
    mass ((L.realization ρ (R.onSource ρ (L.realization ρ) u v)).val c.out) =
      mass ((L.realization ρ v).val (R.shift u c).out) := by
  change mass ((L.realization ρ ((L.realization ρ).symm
    (R.onForms ρ u (L.realization ρ v)))).val c.out) = _
  rw [LinearEquiv.apply_symm_apply]
  exact L.mass_of_class ρ h (L.realization ρ v) (c.out * R.scalar (R.lift u))

theorem norm_preserved (h : L.PreservesMass ρ) (u : G) (v : L.Hilbert n) :
    ‖R.onSource ρ (L.realization ρ) u v‖ = ‖v‖ := by
  let _ := R.action
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [L.norm_formula ρ, L.norm_formula ρ v]
  exact Fintype.sum_equiv (MulAction.toPerm u : Equiv.Perm L.Points) _ _ (R.mass_shift ρ h u v)

end Inequality.Ramification.Reduction
end
