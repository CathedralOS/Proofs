import IntegralSchur

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

theorem scale_nonzero (s : BasisIndex D) : sourceScale D s ≠ 0 := by
  intro eq
  apply size_ne D s
  rw [← scale_squared, eq, zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- Raw polynomial coordinates to the normalized and enumerated coefficient space. -/
def normalized : (BasisIndex D → ℂ) ≃ₗ[ℂ] Vec (Fintype.card (Index D)) where
  toFun v i := sourceScale D (enumerate D i) * v (enumerate D i)
  invFun v s := (sourceScale D s)⁻¹ * v ((enumerate D).symm s)
  left_inv v := by
    funext s
    simp [inv_mul_cancel_left₀ (scale_nonzero D s)]
  right_inv v := by
    funext i
    simp [mul_inv_cancel_left₀ (scale_nonzero D _)]
  map_add' v w := by ext; simp [mul_add]
  map_smul' r v := by ext; simp [mul_left_comm]

theorem normalized_action (g : (standard D).rational) (v : BasisIndex D → ℂ) :
    normalized D (sourceSchur D g *ᵥ v) =
      sourceAction D g (normalized D v) := by
  funext i
  let R := (productAction (factor D) g).val
  let e := enumerate D
  change sourceScale D (e i) * (∑ s, sourceSchur D g (e i) s * v s) =
    ∑ j, R (e i) (e j) * (sourceScale D (e j) * v (e j))
  rw [Finset.mul_sum]
  symm
  apply Fintype.sum_equiv e
  intro j
  rw [coordinates, ← mul_assoc (sourceScale D (e i)), mul_inv_cancel_left₀ (scale_nonzero D _)]
  exact (mul_assoc _ _ _).symm

include hl in
/-- Rational scalar matrices act through the conjugated CM weight. -/
theorem source_scalar (g : (standard D).rational) (z : E D)
    (scalar : (standard D).matrices g = z • (1 : Mat D (E D)))
    (v : Vec (Fintype.card (Index D))) :
    sourceAction D g v = fixedLift D (centralWeight D z) • v := by
  have one : (arithmeticSchur D 1).map (fixedLift D) = 1 := by
    simpa only [map_one, schur_one D hl] using arithmetic_embedding D hl 1
  have eq : sourceSchur D g = fixedLift D (centralWeight D z) •
      (1 : Matrix (BasisIndex D) (BasisIndex D) ℂ) := by
    rw [← arithmetic_embedding D hl, scalar, arithmetic_scale, ← one]
    ext i j
    exact map_mul (fixedLift D) _ _
  obtain ⟨x, rfl⟩ := (normalized D).surjective v
  rw [← normalized_action, eq, Matrix.smul_mulVec, Matrix.one_mulVec, map_smul]

end Inequality.Ramification.Symmetric
end
