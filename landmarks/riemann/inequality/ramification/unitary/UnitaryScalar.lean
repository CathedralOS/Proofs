import RationalPoints
import AdelicScaling

noncomputable section
namespace Inequality.Ramification.Definite
open New Quadratic.Level Quadratic.Level.Finite Matrix
attribute [local instance] Quadratic.Level.residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff)) [StarRing (A D)]

theorem scalar_mem (conj : ∀ x, insertAt (n D) (Star.star x) = Star.star (insertAt (n D) x))
    (z : fractions D) : FiniteGroup.scalarMatrix D z ∈ Ambient D := by
  have norm : (localScalar D z).val * Star.star (localScalar D z).val = 1 :=
    norm_map (insertAt (n D)) conj (globalNorm z)
  apply Matrix.diagonal_mem_unitary.mpr
  exact ⟨funext fun _ => (mul_comm _ _).trans norm, funext fun _ => norm⟩

theorem contains (diagonal : ∀ x, embed D (Star.star x) = Star.star (embed D x))
    (localMap : ∀ x, insertAt (n D) (Star.star x) = Star.star (insertAt (n D) x)) :
    (group D diagonal).Contains :=
  fun z => ⟨⟨_, scalar_mem D localMap z⟩, rfl⟩

end Inequality.Ramification.Definite
end
