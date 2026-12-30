import IntegralRank

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

def multiplicity (s : BasisIndex D) : ℕ :=
  ∏ τ, (univ.filter fun x : WordsAt D τ => label x = s τ).card

theorem conjugate_scale (s : BasisIndex D) (σ : ℂ ≃+* ℂ) :
    ‖σ (sourceScale D s)‖ ^ 2 = (multiplicity D s : ℝ) := by
  rw [← norm_pow, ← map_pow, scale_squared]
  have eq : sourceSize D s = (multiplicity D s : ℂ) := by
    simp only [sourceSize, fiberSize, multiplicity, Nat.cast_prod]
  rw [eq, map_natCast, Complex.norm_natCast]

theorem count_bound (s : BasisIndex D) :
    multiplicity D s ≤ width D ^ totalDegree D := by
  rw [← degree_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun τ _ => ?_)
  refine le_trans (card_filter_le _ _) ?_
  simp [WordsAt, Word]

theorem twist_scale (s : BasisIndex D) (σ : ℂ ≃+* ℂ) :
    σ (Star.star (sourceScale D s)) = Star.star (σ (sourceScale D s)) := by
  have real : Star.star (sourceScale D s) = sourceScale D s := by simp [sourceScale, scale]
  have sq : σ (sourceScale D s) ^ 2 = sourceScale D s ^ 2 := by
    rw [← map_pow, scale_squared]
    simp [sourceSize, fiberSize]
  rw [real]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h | h <;> simp [h, real]

include hl in
theorem twist_entry (g : (standard D).rational) (s t : BasisIndex D) (σ : ℂ ≃+* ℂ) :
    σ (Star.star (sourceSchur D g s t)) = Star.star (σ (sourceSchur D g s t)) := by
  rw [← arithmetic_embedding D hl, Matrix.map_apply]
  let x := arithmeticSchur D ((standard D).matrices g) s t
  let e := σ.toRingHom.comp (fixedLift D).toRingHom
  exact (congrArg σ (IsCMField.complexEmbedding_complexConj _ (fixedLift D).toRingHom x).symm).trans
    (IsCMField.complexEmbedding_complexConj _ e x)

end Inequality.Ramification.Symmetric
end
