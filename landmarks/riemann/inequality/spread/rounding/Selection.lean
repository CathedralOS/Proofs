noncomputable section
namespace Inequality.Spread
open Real Module Submodule

variable {s t : ℕ} {G : Type}

-- Squaring a tangent at half the exponent pays for the extra quadratic
-- term. The uncorrected linear tangent loses that term at every step.
private theorem quadratic {a : ℝ} (ha : 0 < a) (cap : a ≤ 4 / 3) :
    1 - a ≤ exp (-(a + a ^ 2 / 4)) := by
  let v := a + a ^ 2 / 4
  have small : 0 ≤ 1 - v / 2 := by
    unfold v
    nlinarith [show a ^ 2 ≤ (4 / 3 : ℝ) ^ 2 by gcongr]
  have grow : a ^ 2 ≤ v ^ 2 := by
    have : a ≤ v := le_add_of_nonneg_right (by positivity)
    gcongr
  calc
    _ ≤ (1 - v / 2) ^ 2 := by
      have h : v = a + a ^ 2 / 4 := rfl
      linarith only [grow, h]
    _ ≤ exp (-(v / 2)) ^ 2 :=
      pow_le_pow_left₀ small (one_sub_le_exp_neg _) _
    _ = exp (-v) := by rw [sq, ← exp_add]; ring_nf

private theorem iterateQuadratic {b a : ℝ} (ha : 0 < a) (cap : a ≤ 4 / 3)
    (A : G → Vec s →ₗ[ℂ] Vec t)
    (choose : ∀ F, ∃ g, gap b (F ⊔ (A g).range) ≤ (1 - a) * gap b F) (l : ℕ) :
    ∃ u : Finset G, u.card ≤ l ∧
      gap b (⨆ g ∈ u, (A g).range) ≤ exp (-(l * (a + a ^ 2 / 4))) * t := by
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
      refine (Transported.contract ℝ (· ≤ ·) (· * ·) (fun _ _ _ => le_trans) 0
        _ _ _ (exp (-(a + a ^ 2 / 4))) _
        (fun _ _ _ => mul_le_mul_of_nonneg_left) (fun _ _ _ => mul_le_mul_of_nonneg_right)
        bound active.le ih (quadratic ha cap) (exp_pos _).le).trans_eq ?_
      rw [← mul_assoc, ← exp_add]
      push_cast
      ring_nf
    · exact ⟨u, Nat.le.step card, (le_of_not_gt active).trans (by positivity)⟩

-- Rounding down loses less than one a. The extra exponent accumulated
-- over the whole family is at least a as soon as l*a ≥ 4.
private theorem rounding {L a : ℝ} (hl : 45 ≤ L) (ha : 0 < a) (cap : a ≤ 4 / 3) :
    ∃ l : ℕ, l * a ≤ 2 * L - 1 / 2 ∧ 2 * L - 1 / 2 ≤ l * (a + a ^ 2 / 4) := by
  let l := ⌊(2 * L - 1 / 2) / a⌋₊
  have below : (l : ℝ) * a ≤ 2 * L - 1 / 2 :=
    (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg (by linarith) ha.le))
  have above : 2 * L - 1 / 2 < (l + 1 : ℝ) * a :=
    (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have room : 4 ≤ (l : ℝ) * a := by linarith
  exact ⟨l, below, by linarith only [above, mul_le_mul_of_nonneg_right room ha.le]⟩

theorem roundedFamily {p : ℕ} {L : ℝ} (hl : 45 ≤ L) (ht : 0 < t) (hp : 0 < p) (small : s ≤ p)
    (A : G → Vec s →ₗ[ℂ] Vec t)
    (choose : ∀ F, ∃ g, gap (exp L) (F ⊔ (A g).range) ≤
      (1 - p / (2 * (t : ℝ))) * gap (exp L) F) :
    ∃ u : Finset G,
      (u.card : ℝ) * s ≤ 2 * t * (2 * L - 1 / 2) ∧
      (1 - 4 / exp L ^ 2) * t ≤ finrank ℂ ↥(⨆ g ∈ u, (A g).range) := by
  let a : ℝ := p / (2 * (t : ℝ))
  have hb : 2 ≤ exp L := by linarith [add_one_le_exp L]
  have tp : (0 : ℝ) < t := by exact_mod_cast ht
  have ha : 0 < a := by unfold a; positivity
  have cap : a ≤ 4 / 3 := rateBound hb ht A choose ha
  obtain ⟨l, low, high⟩ := rounding hl ha cap
  obtain ⟨u, card, decay⟩ := iterateQuadratic ha cap A choose l
  refine ⟨u, ?_, ?_⟩
  · calc
      _ ≤ (l : ℝ) * p := by gcongr
      _ = 2 * t * (l * a) := by unfold a; field_simp
      _ ≤ _ := by gcongr
  · have two : exp (1 / 2) ≤ 3 := by
      have h := one_sub_le_exp_neg ((1 : ℝ) / 2)
      rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at h
      linarith
    have shrunk : exp (-(l * (a + a ^ 2 / 4))) ≤ 3 / exp L ^ 2 := by
      refine (exp_le_exp.mpr (neg_le_neg high)).trans ?_
      rw [neg_sub, exp_sub, two_mul, exp_add, ← sq]
      exact div_le_div_of_nonneg_right two (by positivity)
    have h := decay.trans (mul_le_mul_of_nonneg_right shrunk tp.le)
    unfold gap at h
    rw [show (1 - 4 / exp L ^ 2) * t = (t : ℝ) - t / exp L ^ 2 - 3 / exp L ^ 2 * t by ring]
    linarith only [h]

end Inequality.Spread
end
