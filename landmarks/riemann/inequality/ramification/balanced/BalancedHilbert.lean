import BalancedForms

noncomputable section
namespace Inequality.Ramification.Balanced
open Module

variable {S : Type} [AddCommGroup S] [Module ℂ S]

open New Residues Quadratic.Level Quadratic.Level.Finite Definite
open _root_.Inequality.Ramification.Symmetric

theorem mapped_range {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
    (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {H Z : Type} [Group H] [Group Z] {L : Levels H}
    (R : Reduction L Z (UnitsAt K)) {n : ℕ}
    (ρ : Representation ℂ L.rational (Vec n)) [FiniteDimensional ℂ S]
    (e : S ≃ₗ[ℂ] L.forms ρ) :
    (LinearMap.range (restriction K (R.onSource ρ e))).map e.toLinearMap =
      space K (R.onForms ρ) := by
  have hit (v : S) :
      v ∈ LinearMap.range (restriction K (R.onSource ρ e)) ↔ e v ∈ space K (R.onForms ρ) := by
    rw [equations K (R.onSource ρ e) v]
    simp only [space, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sum_apply]
    apply forall_congr'
    intro i
    rw [← e.map_eq_zero_iff, map_sum]
    have step (u : UnitsAt K) : e (R.onSource ρ e u v) = R.onForms ρ u (e v) :=
      e.apply_symm_apply _
    simp only [step]
  ext f
  obtain ⟨v, rfl⟩ := e.surjective f
  exact ⟨by
    rintro ⟨w, hw, h⟩
    exact (hit v).mp ((e.injective h : w = v) ▸ hw),
    fun h => ⟨v, (hit v).mpr h, rfl⟩⟩

attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

/-- Pull back these integral forms by the actual Hilbert realization. -/
theorem hilbert_span [Fintype (standardLevel D hl).Points] :
    let R := ((standard D).scaling (supported D) hl).reduction hl
    let e := (standardLevel D hl).realization (sourceAction D)
    Submodule.span ℂ {v | e v ∈ balancedForms D hl} =
      LinearMap.range (restriction (D := D) (residue D) (R.onSource (sourceAction D) e)) := by
  intro R e
  apply Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective
  rw [Submodule.map_span]
  have hit : e.toLinearMap '' {v | e v ∈ balancedForms D hl} =
      (balancedForms D hl : Set (SourceForms D hl)) :=
    Set.image_preimage_eq _ e.surjective
  rw [hit]
  exact (source_span D hl).trans
    (mapped_range (D := D) (residue D) R (sourceAction D) e).symm

end Inequality.Ramification.Balanced
end
