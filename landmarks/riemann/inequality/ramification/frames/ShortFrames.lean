import IntegralGram

noncomputable section
namespace Inequality.Ramification.Frames
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

/-- Independent rational columns inside each moved lattice, with
    one entry bound across all embeddings and all translates. -/
def ShortBases (B : ℝ) : Prop :=
  ∀ X : Ambient D, ∃ Y : BasisMatrix (E D) (Fin (width D)),
    Integral ((X⁻¹).val * Y.val.map (embed D)) ∧ Small B Y

theorem bounded {B : ℝ} (frames : ShortBases D B) : Denominators.Bounded D := by
  let ι := Fin (width D)
  let C := (Fintype.card ι : ℝ) * B ^ 2
  obtain ⟨r, hr, models⟩ := clear_models (E D) ι C
  refine ⟨r, hr, ?_⟩
  intro X
  obtain ⟨Y, integral, small⟩ := frames X
  have conj (σ : E D →+* ℂ) (x : E D) : σ (Star.star x) = Star.star (σ x) :=
    IsCMField.complexEmbedding_complexConj _ σ x
  let M : Patterns (E D) ι C :=
    ⟨gram Y, ⟨Y, rfl⟩, fun i j => ⟨integral_gram X Y integral i j, bound conj small i j⟩⟩
  let T := model M
  have same : gram Y = gram T := M.property.1.choose_spec.symm
  let g : Definite.Rational D := ⟨Y.val * (T⁻¹).val, Frames.compare Y T same⟩
  let γ : (standard D).rational := ⟨includePoints D (fun x => (star_embed D x).symm) g, g, rfl⟩
  have eq : γ.val.val = (Y.val * (T⁻¹).val).map (embed D) := rfl
  have cleared : Clears (r : O D) ((X⁻¹ * γ.val).val) := by
    change Clears (r : O D) ((X⁻¹).val * γ.val.val)
    rw [eq, Matrix.map_mul, ← Matrix.mul_assoc]
    exact clears_mul integral (rational_clear (T⁻¹) (models M))
  refine ⟨γ⁻¹, ?_⟩
  have h := Denominators.inverse D (r := r) (X := X⁻¹ * γ.val) cleared
  rw [mul_inv_rev, inv_inv] at h
  exact h

end Inequality.Ramification.Frames
end
