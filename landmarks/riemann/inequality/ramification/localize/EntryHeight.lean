import FrameClearing
import OrbitHeight

noncomputable section
namespace Inequality.Ramification.Localize
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
open _root_.Inequality.Ramification.Symmetric
attribute [local instance] Quadratic.Level.residueClass adelicStar

theorem orbit_bound {k a : ℕ} {B : ℝ} (nonneg : 0 ≤ B)
    (A : Matrix (Fin k) (Fin k) ℂ) (small : ∀ i j, ‖A i j‖ ≤ B) (s t : Sym (Fin k) a) :
    ‖orbitEntry A s t‖ ≤ (k * B) ^ a := by
  unfold orbitEntry
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Word k a, B ^ a := by
      apply sum_le_sum
      intro y _
      split_ifs
      · rw [norm_prod]
        refine le_trans (b := ∏ _ : Fin a, B) (prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun _ _ => small _ _))
          (by simp)
      · rw [norm_zero]; exact pow_nonneg nonneg _
    _ = _ := by simp [Word, mul_pow]

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

open Frames

/-- The orbit weights count each word exactly once. -/
theorem count_words :
    ∑ s : BasisIndex D, multiplicity D s = width D ^ totalDegree D := by
  let f (τ : Label D) (s : SymbolsAt D τ) :=
    (univ.filter fun x : WordsAt D τ => label x = s).card
  have sum_f (τ : Label D) : ∑ s, f τ s = width D ^ Weights.degree D τ := by
    unfold f
    rw [sum_card_fiberwise_eq_card_filter]
    simp [WordsAt, Word]
  change ∑ s : BasisIndex D, ∏ τ, f τ (s τ) = _
  rw [← Fintype.prod_sum]
  simp only [sum_f, Finset.prod_pow_eq_pow_sum, degree_sum]

theorem entry_bound {B : ℝ} (nonneg : 0 ≤ B) (Y : Frame D) (small : Small B Y)
    (σ : ℂ ≃+* ℂ) (s t : BasisIndex D) :
    ‖σ (action D Y.val s t)‖ ≤ ((width D : ℝ) * B) ^ totalDegree D := by
  let φ := σ.toRingHom.comp (fixedLift D).toRingHom
  change ‖φ (∏ τ, orbitEntry (Y.val.map (conjugateAt D τ)) (s τ) (t τ))‖ ≤ _
  rw [map_prod, norm_prod, ← degree_sum, ← Finset.prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro τ _
  rw [map_orbit]
  exact orbit_bound nonneg _ (small (φ.comp (conjugateAt D τ))) (s τ) (t τ)

theorem column_bound {B : ℝ} (width_le : (width D : ℝ) ≤ B) (Y : Frame D)
    (small : Small B Y) (σ : ℂ ≃+* ℂ) (t : BasisIndex D) :
    ∑ s, (multiplicity D s : ℝ) * ‖σ (action D Y.val s t)‖ ^ 2 ≤
      (B ^ 5) ^ totalDegree D := by
  have nonneg := (Nat.cast_nonneg (α := ℝ) (width D)).trans width_le
  calc
    _ ≤ ∑ s : BasisIndex D, (multiplicity D s : ℝ) *
        (((width D : ℝ) * B) ^ totalDegree D) ^ 2 := by
      exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (entry_bound D nonneg Y small σ s t) 2)
        (Nat.cast_nonneg _)
    _ = ((width D : ℝ) * ((width D : ℝ) * B) ^ 2) ^ totalDegree D := by
      rw [← sum_mul, ← Nat.cast_sum, count_words, Nat.cast_pow,
        mul_pow (width D : ℝ) (((width D : ℝ) * B) ^ 2),
        pow_right_comm ((width D : ℝ) * B)]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ ≤ B * (B * B) ^ 2 := mul_le_mul width_le
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right width_le nonneg) _)
          (sq_nonneg _) nonneg
        _ = B ^ 5 := by ring

end Inequality.Ramification.Localize
end
