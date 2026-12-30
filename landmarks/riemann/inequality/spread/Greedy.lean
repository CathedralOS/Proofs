noncomputable section
namespace Inequality.Spread
open Real Module Submodule

variable {s t : ℕ} {G : Type}

private theorem iterate {b rate : ℝ} (A : G → Vec s →ₗ[ℂ] Vec t)
    (choose : ∀ F, ∃ g, gap b (F ⊔ (A g).range) ≤ (1 - rate) * gap b F) (l : ℕ) :
    ∃ u : Finset G, u.card ≤ l ∧
      gap b (⨆ g ∈ u, (A g).range) ≤ exp (-(l * rate)) * t := by
  classical
  induction l with
  | zero =>
    refine ⟨∅, Nat.le_refl 0, ?_⟩
    simp only [gap, Nat.cast_zero, zero_mul, neg_zero, exp_zero, one_mul]
    exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
  | succ l ih =>
    obtain ⟨u, card, ih⟩ := ih
    let F := ⨆ g ∈ u, (A g).range
    by_cases active : 0 < gap b F
    · obtain ⟨g, bound⟩ := choose F
      refine ⟨insert g u, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ card), ?_⟩
      rw [Finset.iSup_insert, sup_comm]
      have contracted : gap b (F ⊔ (A g).range) ≤ exp (-rate) * (exp (-(l * rate)) * t) :=
        Transported.contract ℝ (· ≤ ·) (· * ·) (fun _ _ _ => le_trans) 0
          _ _ _ (exp (-rate)) _
          (fun _ _ _ => mul_le_mul_of_nonneg_left) (fun _ _ _ => mul_le_mul_of_nonneg_right)
          bound active.le ih (one_sub_le_exp_neg rate) (exp_pos _).le
      refine contracted.trans_eq ?_
      rw [← mul_assoc, ← exp_add]
      push_cast
      ring_nf
    · exact ⟨u, Nat.le.step card, (le_of_not_gt active).trans (by positivity)⟩

private theorem logBudget {b : ℝ} (hb : 2 ≤ b) :
    log (b ^ 2 / 3) + 4 / 3 ≤ log (1 + 2 * b ^ 2) := by
  have bp := two_pos.trans_le hb
  have extra : 4 / 3 ≤ log 6 := by
    have two := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    have mid := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (3 / 2)⁻¹)
    rw [log_inv] at two mid
    rw [show (6 : ℝ) = (2 * (3 / 2)) * 2 by norm_num,
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
    linarith
  refine (add_le_add_right extra _).trans ?_
  rw [← log_mul (by positivity) (by norm_num)]
  exact log_le_log (by positivity) (by linarith)

-- The bottom subspace already limits the rate. This matters because the
-- number of steps must be rounded upwards to an integer.
private theorem rateBound {b rate : ℝ} (hb : 2 ≤ b) (ht : 0 < t)
    (A : G → Vec s →ₗ[ℂ] Vec t)
    (choose : ∀ F, ∃ g, gap b (F ⊔ (A g).range) ≤ (1 - rate) * gap b F)
    (hr : 0 < rate) : rate ≤ 4 / 3 := by
  obtain ⟨g, bound⟩ := choose ⊥
  simp only [gap, finrank_bot, Nat.cast_zero, sub_zero] at bound
  have dim : (finrank ℂ ↥(⊥ ⊔ (A g).range) : ℝ) ≤ t := by
    exact_mod_cast (show finrank ℂ ↥(⊥ ⊔ (A g).range) ≤ t by
      simpa [Vec] using Submodule.finrank_le (⊥ ⊔ (A g).range))
  have tp : (0 : ℝ) < t := by exact_mod_cast ht
  have bp := two_pos.trans_le hb
  have tiny : (t : ℝ) / b ^ 2 ≤ t / 4 :=
    div_le_div_of_nonneg_left tp.le (by norm_num) (by nlinarith)
  apply le_of_mul_le_mul_right _ tp
  linarith only [bound, dim, mul_le_mul_of_nonneg_left tiny hr.le]

theorem few {p : ℕ} {b : ℝ} (hb : 2 ≤ b) (ht : 0 < t) (hp : 0 < p) (small : s ≤ p)
    (A : G → Vec s →ₗ[ℂ] Vec t)
    (choose : ∀ F, ∃ g, gap b (F ⊔ (A g).range) ≤ (1 - p / (2 * (t : ℝ))) * gap b F) :
    ∃ u : Finset G,
      (u.card : ℝ) * s ≤ 2 * t * log (1 + 2 * b ^ 2) ∧
      (1 - 4 / b ^ 2) * t ≤ finrank ℂ ↥(⨆ g ∈ u, (A g).range) := by
  let rate : ℝ := p / (2 * (t : ℝ))
  have bp := two_pos.trans_le hb
  have tp : (0 : ℝ) < t := by exact_mod_cast ht
  have hr : 0 < rate := by unfold rate; positivity
  have cap : rate ≤ 4 / 3 := rateBound hb ht A choose hr
  have lpos : 0 ≤ log (b ^ 2 / 3) := log_nonneg (by nlinarith)
  let l := ⌈log (b ^ 2 / 3) / rate⌉₊
  have low : log (b ^ 2 / 3) ≤ l * rate := (div_le_iff₀ hr).mp (Nat.le_ceil _)
  have high : (l : ℝ) * rate ≤ log (1 + 2 * b ^ 2) := by
    have ceil : (l : ℝ) < log (b ^ 2 / 3) / rate + 1 :=
      Nat.ceil_lt_add_one (div_nonneg lpos hr.le)
    have := mul_lt_mul_of_pos_right ceil hr
    rw [add_mul, div_mul_cancel₀ _ hr.ne', one_mul] at this
    linarith only [this, cap, logBudget hb]
  obtain ⟨u, card, decay⟩ := iterate A choose l
  refine ⟨u, ?_, ?_⟩
  · calc
      _ ≤ (l : ℝ) * p := by gcongr
      _ = 2 * t * (l * rate) := by unfold rate; field_simp
      _ ≤ _ := by gcongr
  · have shrunk : exp (-(l * rate)) ≤ 3 / b ^ 2 := by
      refine (exp_le_exp.mpr (neg_le_neg low)).trans_eq ?_
      rw [exp_neg, exp_log (by positivity), inv_div]
    have h := decay.trans (mul_le_mul_of_nonneg_right shrunk tp.le)
    unfold gap at h
    rw [show (1 - 4 / b ^ 2) * t = (t : ℝ) - t / b ^ 2 - 3 / b ^ 2 * t by ring]
    linarith only [h]

end Inequality.Spread
end
