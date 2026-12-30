import OrbitHeight

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

open Coefficients Levels

theorem mass_under_twist {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (σ : ℂ ≃+* ℂ) (v : Vec n)
    (commutes : ∀ i j, σ (Star.star (U.val i j)) = Star.star (σ (U.val i j))) :
    mass (σ ∘ (U.val *ᵥ v)) = mass (σ ∘ v) := by
  let M := σ.mapMatrix U.val
  have adj : σ.mapMatrix U.valᴴ = Mᴴ := by
    ext i j
    exact commutes j i
  have unitary : Mᴴ * M = 1 := by
    rw [← adj, show M = σ.mapMatrix U.val from rfl, ← map_mul,
      show U.valᴴ * U.val = 1 from U.property.1, map_one]
  have action : σ ∘ (U.val *ᵥ v) = M *ᵥ (σ ∘ v) := by
    funext i
    simp [M, mulVec, dotProduct]
  apply Complex.ofReal_injective
  rw [action, ← mass_eq, ← mass_eq, star_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, unitary, one_mulVec]

include hl in
theorem twist_action (σ : ℂ ≃+* ℂ) (g : (standard D).rational)
    (v : Vec (Fintype.card (Index D))) :
    mass (σ ∘ sourceAction D g v) = mass (σ ∘ v) := by
  refine mass_under_twist (relabel (enumerate D) (productAction (factor D) g)) σ v ?_
  intro i j
  let s := enumerate D i
  let t := enumerate D j
  let M := (productAction (factor D) g).val
  have recover : M s t = sourceScale D s * sourceSchur D g s t * (sourceScale D t)⁻¹ := by
    rw [coordinates, mul_inv_cancel_left₀ (scale_nonzero D _), mul_inv_cancel_right₀ (scale_nonzero D _)]
  change σ (Star.star (M s t)) = Star.star (σ (M s t))
  simp only [recover, map_mul, star_mul, star_inv₀, map_inv₀, twist_scale, twist_entry D hl]

end Inequality.Ramification.Symmetric
end
