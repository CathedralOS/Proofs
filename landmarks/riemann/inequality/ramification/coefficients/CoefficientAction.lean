import FiniteClassSet

noncomputable section
namespace Inequality.Ramification.Coefficients
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Matrix
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {H : Type} [Group H] {d : ℕ}

def action (f : H →* Matrix.unitaryGroup (Fin d) ℂ) : Representation ℂ H (Vec d) where
  toFun g := Matrix.toLin' (f g).val
  map_one' := by rw [map_one]; exact Matrix.toLin'_one
  map_mul' g h := by rw [map_mul]; exact Matrix.toLin'_mul (f g).val (f h).val

theorem faithful {f : H →* Matrix.unitaryGroup (Fin d) ℂ}
    (inj : Function.Injective f) : Function.Injective (action f) := by
  intro x y h
  exact inj (Subtype.ext (Matrix.toLin'.injective h))

theorem mass_eq (v : Vec d) : Star.star v ⬝ᵥ v = (Levels.mass v : ℂ) := by
  rw [Levels.mass, Complex.ofReal_sum, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  change starRingEnd ℂ (v i) * v i = _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem preserves (L : Levels H) (f : L.rational →* Matrix.unitaryGroup (Fin d) ℂ) :
    L.PreservesMass (action f) := by
  intro g v
  apply Complex.ofReal_injective
  rw [← mass_eq, ← mass_eq]
  change Star.star ((f g).val *ᵥ v) ⬝ᵥ ((f g).val *ᵥ v) = _
  have inv : (f g).valᴴ * (f g).val = 1 := (f g).property.1
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, inv, one_mulVec]

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff)) (σ : E D →+* ℂ)

def atEmbedding : (standard D).rational →* Matrix.unitaryGroup (Fin (width D)) ℂ :=
  (changeRing σ (fun x => IsCMField.complexEmbedding_complexConj _ σ x)).comp
    (identify D (fun x => (star_embed D x).symm)).symm.toMonoidHom

theorem faithful_embedding : Function.Injective (action (atEmbedding D σ)) := by
  apply faithful
  exact (changeRing_injective σ (fun x => IsCMField.complexEmbedding_complexConj _ σ x)
    σ.injective).comp (identify D (fun x => (star_embed D x).symm)).symm.injective

theorem preserves_embedding (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D) :
    (standardLevel D hl).PreservesMass (action (atEmbedding D σ)) :=
  preserves (standardLevel D hl) _

end Inequality.Ramification.Coefficients
end
