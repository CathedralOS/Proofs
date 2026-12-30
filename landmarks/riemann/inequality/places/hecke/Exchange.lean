import MainRatio

noncomputable section
namespace Inequality.Adic.Hecke
open New Real Ratios Finset

variable {P : Parameters} {fields : Construction.Fields} (D : @Data P fields)
  {t : ℕ} {f : Family t} {a : Pairing f} {ρ : f.Twist → ℂ} {direction : ℝ}

theorem twelve (hl : 45 ≤ D.logB) : 12 * D.x₁ ≤ allowance D := by
  obtain ⟨hx, hr, _⟩ := scales D hl
  have hm : (1 : ℝ) ≤ D.m := by
    exact_mod_cast (show 1 ≤ D.m from Nat.succ_le_of_lt
      (Nat.cast_pos.mp ((exp_pos _).trans_le D.m_mem.1)))
  have hk : 0 < (remaining D : ℝ) := by
    exact_mod_cast (show 0 < remaining D by unfold remaining; omega)
  have step : (remaining D : ℝ) ≤ D.r := by
    have m : 1 ≤ D.m := by exact_mod_cast hm
    exact_mod_cast (show remaining D ≤ D.r by unfold remaining; omega)
  have pos : 0 < D.x₁ := exp_pos _
  rw [allowance, le_div_iff₀ (by positivity)]
  calc
    _ = 12 * ((D.m : ℝ) * 1 * (remaining D * D.x₁)) := by ring
    _ ≤ 2 * (2 * ((D.m : ℝ) * D.m * ((5 * D.r) * D.x₁))) := by
      have h : 12 * (remaining D : ℝ) ≤ 2 * (2 * ((D.m : ℝ) * (5 * D.r))) := by
        linarith only [step, mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg D.r),
          (show 0 ≤ (D.r : ℝ) by positivity)]
      linarith only [mul_le_mul_of_nonneg_right h
        (show 0 ≤ (D.m : ℝ) * D.x₁ by positivity)]
    _ ≤ 2 * D.b := by
      have h := Ratios.budget D hl
      push_cast at h
      linarith only [h]
    _ ≤ _ := Projection.twoUnits fields D hl

def cutoff : ℕ := 7 * (D.m / 2)
def point : ℕ := cutoff D + remaining D / 2

theorem counts :
    2 * (point D - cutoff D) = remaining D ∧ cutoff D + D.m + D.m / 2 = 5 * D.m := by
  have em : Even D.m := by
    obtain ⟨e, he, _⟩ := D.exists_m_eq_two_pow
    simp [he, parity_simps]
  have odd : Odd D.r := by
    obtain ⟨e, he⟩ := D.exists_r_eq_three_pow
    rw [he]
    exact (show Odd 3 from ⟨1, rfl⟩).pow
  obtain ⟨i, hi⟩ := em
  obtain ⟨j, hj⟩ := odd
  unfold point cutoff remaining
  omega

def segment (g : ℕ → Place → ℂ) (i j : ℕ) (v : Place) : ℂ :=
  ∏ z ∈ Ioc i j, g z v

theorem segmentCost (g : ℕ → Place → ℂ) (i j : ℕ) (c : ℝ)
    (h : ∀ z ∈ Ioc i j, valuations.Height (fun v => (g z v)⁻¹) c) :
    valuations.Height (fun v => (segment g i j v)⁻¹) ((↑(j - i) : ℝ) * c) := by
  have cost := product _ _ h
  rw [Nat.card_Ioc] at cost
  convert cost using 1
  funext v
  simp [segment, prod_inv_distrib]

-- The center exchange has a main interval after 7m/2. The positive
-- and negative exchanges have lengths m and m/2 and are all ramified.
structure Exchanges (a : Pairing f) (ρ : f.Twist → ℂ) (direction : ℝ) where
  exponent : ℕ
  center : ℕ → Place → ℂ
  plus : ℕ → Place → ℂ
  minus : ℕ → Place → ℂ
  factor : ∀ v, ρ (a.choose v) = (f.level (a.choose v) : ℂ) ^ exponent *
    (segment center 0 (point D) v * (segment plus 0 D.m v * segment minus 0 (D.m / 2) v)) ^ 2
  main : ∀ z ∈ Ioc (cutoff D) (point D), Tests a (center z) D.x₁ (allowance D) direction
  early : ∀ z ∈ Ioc 0 (cutoff D), valuations.Height (fun v => (center z v)⁻¹) D.x₁
  positive : ∀ z ∈ Ioc 0 D.m, valuations.Height (fun v => (plus z v)⁻¹) D.x₁
  negative : ∀ z ∈ Ioc 0 (D.m / 2), valuations.Height (fun v => (minus z v)⁻¹) D.x₁

variable {D}

theorem Exchanges.height (d : Exchanges D a ρ direction) :
    valuations.Height (fun v => (ρ (a.choose v))⁻¹)
      (10 * D.m * D.x₁ + remaining D * (4 * allowance D + 2 * D.x₁ - direction)) := by
  have main := segmentCost _ _ _ _ fun z hz => (d.main z hz).height
  have lower := segmentCost _ _ _ _ d.early
  have signs := valuations.multiply _ _ _ _ (segmentCost _ _ _ _ d.positive)
    (segmentCost _ _ _ _ d.negative)
  have h := valuations.multiply _ _ _ _ (free a (-↑d.exponent))
    (valuations.power (valuations.multiply _ _ _ _
      (valuations.multiply _ _ _ _ lower main) signs) 2)
  convert h using 1
  · funext v
    have eq : segment d.center 0 (point D) v =
        segment d.center 0 (cutoff D) v * segment d.center (cutoff D) (point D) v :=
      (Finset.prod_Ioc_consecutive (fun i => d.center i v) (Nat.zero_le (cutoff D))
        (show cutoff D ≤ point D from Nat.le_add_right _ _)).symm
    simp only [d.factor, eq, Pi.mul_apply, Pi.pow_apply, zpow_neg, zpow_natCast, ← inv_pow, mul_inv]
  · obtain ⟨hc, hr⟩ := counts D
    have h₁ : 2 * (↑(point D - cutoff D) : ℝ) = remaining D := by exact_mod_cast hc
    have h₂ : (cutoff D : ℝ) + D.m + (↑(D.m / 2) : ℝ) = 5 * D.m := by exact_mod_cast hr
    simp only [Nat.sub_zero, Nat.cast_ofNat]
    linarith only [congrArg (· * (4 * allowance D + 2 * D.x₁ - direction)) h₁, congrArg (· * D.x₁) h₂]

-- All ramified ratios, including the secondary ratios in the tests,
-- fit inside one allowance per remaining dimension.
theorem Exchanges.five (d : Exchanges D a ρ direction) (hl : 45 ≤ D.logB) :
    valuations.Height (fun v => (ρ (a.choose v))⁻¹) (remaining D * (5 * allowance D - direction)) := by
  have h := (scales D hl).2.1
  have hm : (D.m : ℝ) ≤ remaining D := by
    exact_mod_cast (show D.m ≤ remaining D by unfold remaining; omega)
  apply increase d.height
  linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ D.x₁ from (exp_pos _).le),
    mul_le_mul_of_nonneg_right (twelve D hl) (Nat.cast_nonneg (remaining D))]

end Inequality.Adic.Hecke
end
