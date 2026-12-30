import NormImage
import FiniteGroup
import FiniteTests

noncomputable section
namespace Inequality.Ramification.Definite
open New NumberField Quadratic.Level Quadratic.Level.Finite
attribute [local instance] Quadratic.Level.residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

abbrev Rational := Matrix.unitaryGroup (Fin (width D)) (E D)

theorem definite (X : Rational D) (σ : E D →+* ℂ) :
    X.val.map σ ∈ Matrix.unitaryGroup (Fin (width D)) ℂ :=
  unitaryMap σ (fun x => IsCMField.complexEmbedding_complexConj _ σ x) X

theorem embed_injective : Function.Injective (embed D) := by
  have nonzero : (1 : A D) ≠ 0 := fun eq => one_not_mem D (eq.symm ▸ (J D).zero_mem)
  let _ : Nontrivial (A D) := ⟨1, 0, nonzero⟩
  exact (embed D).injective

variable [StarRing (A D)]

abbrev Ambient := Matrix.unitaryGroup (Fin (width D)) (A D)

variable (conj : ∀ x, embed D (Star.star x) = Star.star (embed D x))

def includePoints : Rational D →* Ambient D := changeRing (embed D) conj

theorem injective : Function.Injective (includePoints D conj) :=
  changeRing_injective (embed D) conj (embed_injective D)

def identify : Rational D ≃* (includePoints D conj).range :=
  MonoidHom.ofInjective (injective D conj)

/-- The rational subgroup is exactly the image of the full rational
    unitary group under diagonal inclusion. -/
def group : FiniteGroup D (Ambient D) where
  rational := (includePoints D conj).range
  ambient := (Matrix.unitaryGroup (Fin (width D)) (A D)).subtype
  faithful := Subtype.val_injective
  matrices := (Matrix.unitaryGroup (Fin (width D)) (E D)).subtype.comp
    (identify D conj).symm.toMonoidHom
  rational_map γ := by
    have h := (identify D conj).apply_symm_apply γ
    exact congrArg (fun x : (includePoints D conj).range => x.val.val) h.symm
  definite γ := definite D ((identify D conj).symm γ)

end Inequality.Ramification.Definite
end
