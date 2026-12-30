import ReceiveGap
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.Localization.Integer

namespace Quadratic.Level.Height
open NumberField Ideal
open scoped nonZeroDivisors

variable (K : Type) [Field K] [NumberField K]

/-- Reduction modulo any natural number larger than the diameter
of the archimedean ball separates its integral points. -/
theorem separate {B : ℝ} {n : ℕ} (large : 2 * B < n) (a b : 𝓞 K)
    (ha : ∀ σ : K →+* ℂ, ‖σ a.val‖ ≤ B) (hb : ∀ σ : K →+* ℂ, ‖σ b.val‖ ≤ B)
    (same : Ideal.Quotient.mk (span {(n : 𝓞 K)}) a = Ideal.Quotient.mk _ b) : a = b := by
  obtain ⟨q, eq⟩ := mem_span_singleton.mp (Ideal.Quotient.eq.mp same)
  have zero : q = 0 := by
    refine Transported.small_multiple (K →+* ℂ) ℝ (· ≤ ·) (· * ·) 1
      (fun _ => n) (fun σ => ‖σ q.val‖) (fun _ => 2 * B) (q = 0)
      (fun _ _ _ => le_trans) (fun _ _ h => le_mul_of_one_le_right (Nat.cast_nonneg n) h)
      ?_ (fun _ h => (large.not_ge h).elim) ?_
    · intro σ
      have eq' : a.val - b.val = (n : K) * q.val := congrArg (fun z : 𝓞 K => z.val) eq
      have step := congrArg σ eq'
      rw [map_sub, map_mul, map_natCast] at step
      have small := (norm_sub_le (σ a.val) (σ b.val)).trans (add_le_add (ha σ) (hb σ))
      rwa [step, norm_mul, Complex.norm_natCast, ← two_mul] at small
    · intro vanish
      by_contra ne
      obtain ⟨σ, hs⟩ := exists_conjugate_one_le_norm ne
      exact ne (vanish σ hs)
  rwa [zero, mul_zero, sub_eq_zero] at eq

theorem finite_elements (B : ℝ) :
    Set.Finite {x : K | (∃ a : 𝓞 K, x = a.val) ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B} := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (2 * B))
  have pos : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have nonzero : (n : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.cast_pos.mp pos).ne'
  have : Finite (𝓞 K ⧸ span {(n : 𝓞 K)}) :=
    Ring.HasFiniteQuotients.finiteQuotient (span_singleton_eq_bot.ne.mpr nonzero)
  let S := {x : K | (∃ a : 𝓞 K, x = a.val) ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B}
  choose a ha using fun x : S => x.property.1
  have bound (x : S) (σ : K →+* ℂ) : ‖σ (a x).val‖ ≤ B := by
    rw [← ha x]
    exact x.property.2 σ
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun x : S => Ideal.Quotient.mk (span {(n : 𝓞 K)}) (a x))
  intro x y eq
  apply Subtype.ext
  rw [ha x, ha y, separate K ((le_max_right _ _).trans_lt hn) _ _ (bound x) (bound y) eq]

/-- One positive rational integer clears the entire finite family. -/
theorem clear {ι : Type} [Finite ι] (x : ι → K) :
    ∃ r : ℕ, 0 < r ∧ ∀ i, ∃ a : 𝓞 K, (r : K) * x i = a.val := by
  obtain ⟨⟨_, d, hd, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) x
  refine ⟨d.natAbs, Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero hd), fun i => ?_⟩
  obtain ⟨a, ha⟩ := h i
  rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply] at ha
  change a.val = (d : K) * x i at ha
  rcases Int.natAbs_eq d with e | e
  · exact ⟨a, by rw [e, Int.cast_natCast] at ha; exact ha.symm⟩
  · refine ⟨-a, ?_⟩
    rw [e, Int.cast_neg, Int.cast_natCast, neg_mul] at ha
    change _ = -a.val
    rw [ha, neg_neg]

end Quadratic.Level.Height
