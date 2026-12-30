import ReceiveGap
import UnitaryTrace
import Mathlib.NumberTheory.NumberField.House

noncomputable section
namespace Inequality.Ramification.Trace
open Matrix NumberField
open scoped Matrix

variable {E : Type} [Field E] {d : ℕ}

theorem map_trace {A : Type} [CommRing A] (ι : E →+* A) (M : Matrix (Fin d) (Fin d) E) :
    ι M.trace = (M.map ι).trace := by
  simp [Matrix.trace]

/-- Only an additive subgroup is required. An ideal of the entire
    ambient ring would contain no nonzero element of the embedded field
    unless it were the unit ideal. -/
theorem contract {A : Type} [CommRing A] (ι : E →+* A) (J : AddSubgroup A)
    (M : Matrix (Fin d) (Fin d) E) (B C : Matrix (Fin d) (Fin d) A)
    (inverse : B * C = 1)
    (diagonal : ∀ i, (C * M.map ι * B) i i - 1 ∈ J) :
    ι (M.trace - d) ∈ J := by
  rw [map_sub, map_natCast, map_trace]
  have h : (C * M.map ι * B).trace = (M.map ι).trace := by
    rw [Matrix.trace_mul_cycle, inverse, Matrix.one_mul]
  rw [← h]
  simpa [Matrix.trace, Finset.sum_sub_distrib] using J.sum_mem (t := Finset.univ) (f := fun i => (C * M.map ι * B) i i - 1)
    (fun i _ => diagonal i)

/-- A nonzero integral quotient has some conjugate of norm at least
    one. The unitary trace bound excludes that conjugate. -/
theorem identity_of_multiple [NumberField E] (M : Matrix (Fin d) (Fin d) E)
    (unitary : ∀ σ : E →+* ℂ, M.map σ ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (π : E) (large : ∀ σ : E →+* ℂ, 2 * (d : ℝ) < ‖σ π‖)
    (multiple : ∃ q : 𝓞 E, M.trace - d = π * (q : E)) : M = 1 := by
  obtain ⟨q, eq⟩ := multiple
  have zero : q = 0 := by
    refine Transported.small_multiple (E →+* ℂ) ℝ (· ≤ ·) (· * ·) 1
      (fun σ => ‖σ π‖) (fun σ => ‖σ q‖) (fun _ => 2 * (d : ℝ)) (q = 0)
      (fun _ _ _ => le_trans) (fun σ _ h => le_mul_of_one_le_right (norm_nonneg _) h)
      ?_ (fun σ h => ((large σ).not_ge h).elim) ?_
    · intro σ
      have norm := congrArg σ eq
      rw [map_sub, map_trace, map_natCast, map_mul] at norm
      have small := bound (unitary σ)
      rwa [norm, norm_mul] at small
    · intro vanish
      by_contra ne
      obtain ⟨σ, hs⟩ := NumberField.exists_conjugate_one_le_norm ne
      exact ne (vanish σ hs)
  rw [zero, show ((0 : 𝓞 E) : E) = 0 by rfl, mul_zero, sub_eq_zero] at eq
  obtain ⟨σ, _⟩ := NumberField.exists_conjugate_one_le_norm (one_ne_zero : (1 : 𝓞 E) ≠ 0)
  apply Matrix.map_injective σ.injective
  change M.map σ = (1 : Matrix (Fin d) (Fin d) E).map σ
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  exact rigid (unitary σ) (by rw [← map_trace, eq, map_natCast])

end Inequality.Ramification.Trace
end
