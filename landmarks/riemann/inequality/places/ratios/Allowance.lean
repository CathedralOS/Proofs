import Compression

noncomputable section
namespace Inequality.Adic.Ratios
open New Finset Real
variable {P : Parameters} {fields : Construction.Fields} (D : @Data P fields)

-- The rank left after m lifts and the projection denominator budget.
def remaining : ℕ := D.r + 1 - D.m
def allowance : ℝ := D.f * D.a * D.logB ^ 3 / (D.m * (remaining D : ℝ))
def growth : ℝ := 3 * (D.f * D.m * D.b * D.logB ^ 2)

theorem scales (large : 45 ≤ D.logB) :
    1 ≤ D.x ∧ 2 * D.m ≤ D.r ∧ (D.m : ℝ) ^ 2 ≤ 4 * D.x := by
  have hlog : 1 ≤ log D.logB := by
    rw [le_log_iff_exp_le (by linarith)]
    exact Real.exp_one_lt_d9.le.trans (by linarith)
  have hx : 1 ≤ D.logX := by linarith [D.mul_log_logB_le_logX]
  refine ⟨one_le_exp_iff.mpr (by linarith), ?_, ?_⟩
  · have h : (4 : ℝ) ≤ exp (5 * D.logX - D.logX / 2) := by
      linarith [Real.add_one_le_exp (5 * D.logX - D.logX / 2)]
    rw [Real.exp_sub, le_div_iff₀ (exp_pos _)] at h
    exact_mod_cast (show 2 * (D.m : ℝ) ≤ D.r by linarith [D.m_mem.2, D.r_mem.1])
  · calc
      _ ≤ (2 * exp (D.logX / 2)) ^ 2 := by gcongr; exact D.m_mem.2
      _ = 4 * D.x := by rw [mul_pow, sq (exp _), ← exp_add, add_halves]; norm_num [Data.x]

theorem nineUnits (large : 45 ≤ D.logB) (direction : ℝ) :
    growth D + D.r * allowance D +
      (10 * D.m * D.x₁ + remaining D * (6 * allowance D - direction)) ≤
    (9 * (D.f * D.a * D.logB ^ 3) - D.m * remaining D * direction) / (D.m : ℝ) := by
  obtain ⟨hx, hr, hsq⟩ := scales D large
  have hm : 0 < (D.m : ℝ) := (exp_pos _).trans_le D.m_mem.1
  have hk : 0 < (remaining D : ℝ) := by
    exact_mod_cast (show 0 < remaining D by unfold remaining; omega)
  have hrk : (D.r : ℝ) ≤ 2 * remaining D := by
    exact_mod_cast (show D.r ≤ 2 * remaining D by unfold remaining; omega)
  have hl : 0 < D.logB := by linarith
  have ha : 0 ≤ allowance D := by unfold allowance; positivity
  have hcost : (D.m : ℝ) * remaining D * allowance D = D.f * D.a * D.logB ^ 3 := by
    unfold allowance
    field_simp
  have first : growth D * D.m ≤ 12 * (D.f * D.a * D.logB ^ 2) := by
    rw [Data.cast_a, growth]
    have hb : 0 < D.b := exp_pos _
    linarith only [mul_le_mul_of_nonneg_right hsq
      (show 0 ≤ (D.f : ℝ) * D.b * D.logB ^ 2 by positivity)]
  have small : 10 * D.m * D.x₁ * D.m ≤ D.b := by
    have h := budget D large
    push_cast at h
    have hr' : (1 : ℝ) ≤ D.r := by
      exact_mod_cast (show 1 ≤ D.r from Nat.succ_le_of_lt
        (Nat.cast_pos.mp ((exp_pos _).trans_le D.r_mem.1)))
    have hx' : 0 < D.x₁ := exp_pos _
    linarith only [h, mul_le_mul_of_nonneg_right hr'
      (show 0 ≤ (D.m : ℝ) * D.m * D.x₁ by positivity)]
  have second : 10 * D.m * D.x₁ * D.m ≤ D.f * D.a * D.logB ^ 2 := by
    rw [Data.cast_a]
    have hf : (1 : ℝ) ≤ D.f := by exact_mod_cast (show 1 ≤ D.f from Fintype.card_pos)
    have hb : 0 < D.b := exp_pos _
    have hl' : 1 ≤ D.logB ^ 2 := by nlinarith
    refine small.trans ?_
    calc
      D.b = 1 * (1 * D.b) * 1 := by ring
      _ ≤ _ := by gcongr
  have third : (D.r : ℝ) * allowance D * D.m ≤ 2 * (D.f * D.a * D.logB ^ 3) := by
    rw [← hcost]
    linarith only [mul_le_mul_of_nonneg_right hrk (show 0 ≤ allowance D * D.m by positivity)]
  have polynomial : 13 + 8 * D.logB ≤ 9 * D.logB := by nlinarith
  rw [le_div_iff₀ hm]
  linarith only [first, second, third, hcost, mul_le_mul_of_nonneg_right polynomial
    (show 0 ≤ (D.f : ℝ) * D.a * D.logB ^ 2 by positivity)]

theorem costs (large : 45 ≤ D.logB) (direction : ℝ) :
    growth D + D.r * allowance D +
      (10 * D.m * D.x₁ + remaining D * (6 * allowance D - direction)) ≤
    (D.f * D.a * D.logB ^ 4 - D.m * remaining D * direction) / (D.m : ℝ) := by
  refine (nineUnits D large direction).trans ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sub_le_sub ?_ le_rfl
  have hl : 0 ≤ D.logB := by linarith
  exact (mul_le_mul_of_nonneg_right (show 9 ≤ D.logB by linarith)
    (by positivity : 0 ≤ (D.f : ℝ) * D.a * D.logB ^ 3)).trans_eq (by ring)

end Inequality.Adic.Ratios
end
