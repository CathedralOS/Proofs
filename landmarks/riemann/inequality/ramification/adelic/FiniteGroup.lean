import MatrixLevel
import FinitePrincipal
import TrivialStabilizer
import LevelCRT

noncomputable section
namespace Inequality.Ramification
open New Quadratic.Level Quadratic.Level.Finite Matrix
attribute [local instance] Quadratic.Level.residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ}
    {D : @Data P (Quadratic.fields cutoff)} {H : Type} [Group H]

abbrev Mat (D : @Data P (Quadratic.fields cutoff)) (R : Type) :=
  Matrix (Fin (width D)) (Fin (width D)) R

/-- The ambient group acts faithfully by finite adelic matrices.
    Rational elements act via a definite representation over E. -/
structure FiniteGroup (D : @Data P (Quadratic.fields cutoff)) (H : Type) [Group H] where
  rational : Subgroup H
  ambient : H →* Mat D (A D)
  faithful : Function.Injective ambient
  matrices : rational →* Mat D (E D)
  rational_map : ∀ γ : rational, ambient γ.val = (matrices γ).map (embed D)
  definite : ∀ γ (σ : E D →+* ℂ), (matrices γ).map σ ∈ unitaryGroup (Fin (width D)) ℂ

namespace FiniteGroup
variable (G : FiniteGroup D H)

def chosen : Subgroup H := Congruence.subgroup (scale D) H G.ambient

def level : Subgroup H := G.chosen ⊓
  Congruence.subgroup (Quadratic.Level.level D : O D) H G.ambient

def principalData : Principal D H where
  rational := G.rational
  level := G.level
  chosen := G.chosen
  small := inf_le_left
  matrices := G.matrices
  faithful := by
    intro a b eq
    apply Subtype.ext
    apply G.faithful
    rw [G.rational_map, G.rational_map, eq]
  definite := G.definite
  A := A D
  embed := embed D
  J := J D
  integral := integral D
  congruence x γ h := by
    refine ⟨G.ambient x, G.ambient x⁻¹, ?_, ?_⟩
    · rw [← map_mul, mul_inv_cancel, map_one]
    · intro i
      have entry := h.1 i i
      rw [map_mul, map_mul, G.rational_map, Matrix.sub_apply, Matrix.one_apply_eq] at entry
      exact entry

end FiniteGroup
end Inequality.Ramification
end
