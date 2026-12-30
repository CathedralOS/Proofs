import TestPairs

noncomputable section
namespace Inequality.Adic.Hecke
open Real Finset Ratios

variable {t : ℕ} {f : Family t} {a : Pairing f} {ratio : Place → ℂ}
  {x B direction : ℝ}

-- Level powers are free at all the chosen places, including negative powers.
theorem free (a : Pairing f) (e : ℤ) :
    valuations.Height (fun v => (f.level (a.choose v) : ℂ) ^ e) 0 := by
  refine ⟨1, 0, 0, one_ne_zero, by simp, fun v => ?_, by simp⟩
  change value v (1 * (f.level (a.choose v) : ℂ) ^ e) ≤ exp 0
  rw [one_mul, ← levelSquare, map_pow, levelUnit _ _ _ (a.allowed v), one_pow, exp_zero]

abbrev Forms (n : ℕ) := EuclideanSpace ℂ (Fin n)

-- J is the sum of jet sizes. The prime sum is J − direction.
structure Tests (a : Pairing f) (ratio : Place → ℂ) (x B direction : ℝ) where
  n : Place → ℕ
  lift : ∀ v, Forms (n v)
  test : ∀ v, Set (Forms (n v))
  untwisted : ℂ
  J : ℝ
  initial : valuations.Height (fun _ => untwisted) (B - J)
  e : ℕ
  normRatio : ∀ v, (ratio v)⁻¹ = (f.level (a.choose v) : ℂ) ^ e *
    (untwisted / (‖lift v‖ : ℂ) ^ 2)
  r : Place → ℂ
  real : ∀ v, Star.star (r v) = r v
  regular : ∀ v, r v ≠ 0
  ramified : valuations.Height (fun v => (r v)⁻¹) x
  c : ℂ
  nz : c ≠ 0
  small : ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ exp B
  loss : ℕ → ℝ
  total : ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) → 2 * ∑ p ∈ T, loss p ≤ J - direction
  witness : ∀ v w, prime w = prime v → ∃ u ∈ test v,
    value w (c * r v) * exp (-loss (prime v)) ≤ value w (inner ℂ u (lift v))
  β : ℕ → ℝ
  budget : ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) → ∑ p ∈ T, β p ≤ B
  projection : ∀ v, ∀ u ∈ test v, ∀ w ∈ test v, value v (projected (lift v) u w) ≤ exp (β (prime v))

namespace Tests
variable (d : Tests a ratio x B direction)

-- Choose two test forms independently; there is no assumption that
-- the choice of twist at the conjugate place equals the original one.
theorem auxiliary :
    ∃ p : Place → ℂ, (∀ v, p v ≠ 0) ∧
      valuations.Height (fun v => p v / (‖d.lift v‖ : ℂ) ^ 2) B ∧
      valuations.Height (fun v => d.r v ^ 2 / p v) (2 * B + (d.J - direction)) := by
  choose u hu first using fun v => d.witness v v rfl
  choose w hw second using fun v => d.witness v (conjugate v) rfl
  let p := fun v => inner ℂ (u v) (d.lift v) * inner ℂ (d.lift v) (w v)
  have bound (v) : value v (d.c * Star.star d.c * d.r v ^ 2) *
      exp (-(d.loss (prime v) + d.loss (prime v))) ≤ value v (p v) :=
    testProduct v (d.real v) (first v) (second v)
  have positive (v) : 0 < value v (p v) := by
    have hn := mul_ne_zero (mul_ne_zero d.nz (star_ne_zero.mpr d.nz)) (pow_ne_zero 2 (d.regular v))
    exact (mul_pos (norm_pos_iff.mpr ((map_ne_zero_iff v.iso v.iso.injective).mpr hn))
      (exp_pos _)).trans_le (bound v)
  refine ⟨p, fun v h => (positive v).ne' (by rw [h, map_zero]), ?_, ?_⟩
  · refine ⟨1, 0, d.β, one_ne_zero, by simp, fun v => ?_, fun T h => by simpa using d.budget T h⟩
    change value v (1 * (p v / _)) ≤ _
    rw [one_mul]
    simpa only [projected_eq] using d.projection v _ (hu v) _ (hw v)
  · refine ⟨d.c * Star.star d.c, B + B, fun l => d.loss l + d.loss l,
      mul_ne_zero d.nz (star_ne_zero.mpr d.nz), fun σ => ?_, fun v => ?_, fun T h => ?_⟩
    · rw [map_mul, norm_mul, exp_add]
      exact mul_le_mul (d.small σ) (d.small (starRingAut.trans σ)) (norm_nonneg _) (exp_pos _).le
    · change value v (_ * (_ / p v)) ≤ _
      rw [← mul_div_assoc, map_div₀, div_le_iff₀ (positive v), mul_comm (exp _),
        ← div_le_iff₀ (exp_pos _), div_eq_mul_inv, ← exp_neg]
      exact bound v
    · rw [sum_add_distrib]
      linarith [d.total T h]

theorem height (d : Tests a ratio x B direction) :
    valuations.Height (fun v => (ratio v)⁻¹) (4 * B + 2 * x - direction) := by
  obtain ⟨p, hp, projection, pair⟩ := d.auxiliary
  have h := valuations.multiply _ _ _ _ (free a d.e) (valuations.multiply _ _ _ _ d.initial
    (valuations.multiply _ _ _ _ projection (valuations.multiply _ _ _ _
      (valuations.power d.ramified 2) pair)))
  refine increase ?_ (show 0 + (B - d.J + (B + ((2 : ℕ) * x + (2 * B + (d.J - direction)))))
      ≤ 4 * B + 2 * x - direction by push_cast; linarith)
  convert h using 1
  funext v
  simp only [Pi.mul_apply, Pi.pow_apply, d.normRatio, zpow_natCast,
    recover _ (hp v) (d.regular v)]
  rw [div_eq_mul_inv]

end Tests
end Inequality.Adic.Hecke
end
