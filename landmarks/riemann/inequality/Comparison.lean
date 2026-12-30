
namespace Inequality
open Filter Real Estimate New

-- Since b = exp L ≥ 1 + L, the retained family fills at least 499/500
-- of the target once L ≥ 45.
theorem share {L : ℝ} (hl : 45 ≤ L) :
    499 / 500 ≤ 1 - 4 / (exp L) ^ 2 := by
  have hb : 46 ≤ exp L := by linarith [add_one_le_exp L]
  have h2 : 46 ^ 2 ≤ (exp L) ^ 2 := by gcongr
  have h : 4 / (exp L) ^ 2 ≤ (1 : ℝ) / 500 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith

private theorem logCap {L : ℝ} (hl : 45 ≤ L) :
    log (1 + 2 * (exp L) ^ 2) ≤ 2 * L + 2 := by
  have hb := one_le_exp (show 0 ≤ L by linarith)
  calc
    _ ≤ log (3 * (exp L) ^ 2) := log_le_log (by positivity) (by nlinarith)
    _ = log 3 + 2 * L := by rw [log_mul (by norm_num) (by positivity), log_pow, log_exp]; norm_num
    _ ≤ _ := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

-- The doubled index costs at most (40 L + 40) units. The other two
-- errors cost (1 + 3) L units.
theorem budget {L e : ℝ} (hl : 45 ≤ L) (he : 0 ≤ e) :
    4 * (L * e) + 20 * log (1 + 2 * (exp L) ^ 2) * e ≤
      499 / 500 * (45 * (L * e)) := by
  have h : 4 * L + 20 * log (1 + 2 * (exp L) ^ 2) ≤ (499 / 500) * (45 * L) :=
    by linarith [logCap hl]
  linarith [mul_le_mul_of_nonneg_right h he]

theorem comparison {s t : ℕ} {W : System s t} {L e r : ℝ} (hl : 45 ≤ L) (he : 0 ≤ e)
    (bounds : W.Bounds (exp L) r (L * e) e) : r ≤ 45 * (L * e) := by
  obtain ⟨ht, n, small, many, long⟩ := W.selected bounds he
  have hp : 0 < (t : ℝ) := by exact_mod_cast ht
  have hn : (t : ℝ) * (499 / 500) ≤ n := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (share hl) hp.le).trans many
  have hn' : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have pl : 0 ≤ L := by linarith
  refine Transported.cancel_average ℝ (· ≤ ·) (0 < ·) (· + ·) (· * ·)
    (fun _ _ _ => le_trans) (fun _ _ _ h => add_le_add_left h _)
    (fun _ _ _ h => le_of_add_le_add_left h)
    0 n t (W.main + L * e) r (4 * (L * e) + 20 * log (1 + 2 * (exp L) ^ 2) * e)
    (499 / 500) (45 * (L * e))
    (fun _ _ _ => mul_le_mul_of_nonneg_left) (fun _ _ _ => mul_le_mul_of_nonneg_right)
    (fun a b c => (mul_assoc a b c).symm.le) (fun _ _ _ h u => le_of_mul_le_mul_left u h)
    hn (by exact_mod_cast small) hn' hp.le
    (add_nonneg W.sign (by positivity)) (by positivity) (budget hl he) ?_
  -- Put both sides in the form required by the abstract comparison.
  linarith only [long]

def large (A : Admissible) : Admissible :=
  fun P D => A P D ∧ 45 ≤ D.logB

def Bounds (A : Admissible) : Prop :=
  ∀ {P : Parameters} (D : Scales P), A P D → 45 ≤ D.logB →
    ∃ (s t : ℕ) (W : System s t),
      W.Bounds (exp D.logB) (D.m * D.totalRemainder)
        (D.f * D.a * D.logB ^ 4) (D.f * D.a * D.logB ^ 3)

variable {A : Admissible}

-- The large-data restriction preserves the exact witnesses in Existence.
theorem existsLarge (data : Existence A) : Existence (large A) := by
  intro P ε he small
  have tail : ∀ᶠ x : ℕ in atTop, 45 ≤ (x : ℝ) ^ ε :=
    ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 45
  filter_upwards [data P he small, tail] with x ⟨D, ok, hx, h₁, hb, hm, hr, hl, hB⟩ big
  exact ⟨D, ⟨ok, big.trans hB.1⟩, hx, h₁, hb, hm, hr, hl, hB⟩

theorem sharp (bounds : Bounds A) {P : Parameters} (D : Scales P) (good : large A P D) :
    D.m * D.totalRemainder ≤ 45 * (D.f * D.a * D.logB ^ 4) := by
  obtain ⟨ok, hl⟩ := good
  obtain ⟨s, t, W, h⟩ := bounds D ok hl
  have pl : 0 ≤ D.logB := by linarith
  rw [show (D.f : ℝ) * D.a * D.logB ^ 4 = D.logB * (D.f * D.a * D.logB ^ 3) by ring] at h ⊢
  exact comparison hl (by positivity) h

theorem star (bounds : Bounds A) : Star (large A) := by
  intro P D good
  have hl := good.2
  apply (sharp bounds D good).trans
  exact (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (D.f : ℝ) * D.a * D.logB ^ 4)).trans_eq (by ring)

end Inequality

example {A : Estimate.Admissible} :
    Estimate.Existence A → Estimate.Existence (Inequality.large A) := Inequality.existsLarge
example {A : Estimate.Admissible} :
    Inequality.Bounds A → Estimate.Star (Inequality.large A) := Inequality.star
#print axioms Transported.cancel_average
#print axioms Inequality.existsLarge
#print axioms Inequality.star

namespace Inequality

-- With this share and this error envelope, no coefficient ≤ 44 suffices.
theorem budget44Fails {L : ℝ} (hl : 45 ≤ L) :
    499 / 500 * (44 * L) < 4 * L + 20 * Real.log (1 + 2 * Real.exp L ^ 2) := by
  have h := Real.log_le_log (by positivity : 0 < Real.exp L ^ 2)
    (show Real.exp L ^ 2 ≤ 1 + 2 * Real.exp L ^ 2 by nlinarith [sq_nonneg (Real.exp L)])
  rw [Real.log_pow, Real.log_exp] at h
  norm_num at h
  linarith

-- A signed base invalidates cancellation even with the 499/500 share.
theorem needSign : ¬ (∀ (n t base r : ℝ), 0 < n → n ≤ t → t * (499 / 500) ≤ n →
    t * base + n * r ≤ n * base → r ≤ 0) := by
  intro h
  have := h 499 500 (-499) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

end Inequality
