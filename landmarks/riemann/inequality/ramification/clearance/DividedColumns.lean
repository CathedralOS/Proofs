import ClearedSubgroup
import IntegralGenerators

noncomputable section
namespace Inequality.Ramification.Localize
open Matrix Finset Lean
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
open _root_.Inequality.Ramification.Symmetric
open Frames Divisibility.Colength
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)
    [Fintype (standardLevel D hl).Points]

/-- Stronger tests on individual columns avoid enumerating any residue kernels. -/
theorem divided_columns (r : Divisibility.Rates) (F : SourceForms D hl →ₗ[ℂ] ℂ)
    (columns : ∀ p, Cleared r (F (generator D hl (chosen D hl) p) /
      liftInteger D (divisor D hl p.1))) :
    ∀ x ∈ gaugeForms D hl, Cleared r (F x) := by
  intro x hx
  let b := generator D hl (chosen D hl)
  rw [← b.sum_repr x, map_sum]
  apply (clearedValues r).sum_mem
  intro p _
  let a := numerator D hl ⟨x, hx⟩ p.1 p.2
  have integral : IsIntegral ℤ (liftInteger D a) :=
    a.property.map (fixedLift D).toRingHom.toIntAlgHom
  have coeff : liftInteger D a = liftInteger D (divisor D hl p.1) * b.repr x p := by
    unfold b generator
    rw [Module.Basis.ofEquivFun_repr_apply]
    exact numerator_value D hl ⟨x, hx⟩ p.1 p.2
  have ne : liftInteger D (divisor D hl p.1) ≠ 0 :=
    (map_ne_zero_iff _ (lift_injective D)).mpr (divisor_ne D hl p.1)
  have h := (columns p).scale integral
  rw [coeff, mul_comm _ (b.repr x p), mul_assoc, mul_div_cancel₀ _ ne] at h
  rw [map_smul, smul_eq_mul]
  exact h

end Inequality.Ramification.Localize
end
