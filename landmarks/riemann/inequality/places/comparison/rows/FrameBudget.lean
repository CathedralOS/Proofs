import GluedOperators

noncomputable section
namespace Inequality.Adic.Comparison
open New Real Finset Ratios
variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
  {t : ℕ} {f : Family t} {a : Pairing f} {base : f.Twist}
  {det : f.Twist → ℂ} {direction : ℝ}

/-- The projection pays for r rows while its allowance is divided by
r + 1 - m. The gap between the two exponential scales controls this ratio. -/
theorem residual_rank (hl : 45 ≤ D.logB) :
    (D.r : ℝ) ≤ (1 + 1 / D.logB) * remaining D := by
  have loglog : 1 ≤ log D.logB := by
    rw [le_log_iff_exp_le (by linarith)]
    exact exp_one_lt_d9.le.trans (by linarith)
  have hx : 1 ≤ D.logX := by linarith [D.mul_log_logB_le_logX]
  have hL : D.logB ≤ exp D.logX :=
    (log_le_iff_le_exp (by linarith)).mp (by linarith [D.mul_log_logB_le_logX])
  have diff : 2 * (D.logB + 1) ≤ exp (5 * D.logX - D.logX / 2) := by
    have h : 4 ≤ exp (7 * D.logX / 2) := by
      linarith only [hx, add_one_le_exp (7 * D.logX / 2)]
    rw [show 5 * D.logX - D.logX / 2 = 7 * D.logX / 2 + D.logX by ring, exp_add]
    linarith only [hL, hl, mul_le_mul_of_nonneg_right h (exp_pos D.logX).le]
  rw [exp_sub, le_div_iff₀ (exp_pos _)] at diff
  have counts : (D.m : ℝ) * (D.logB + 1) ≤ D.r := by
    linarith only [diff, D.r_mem.1, mul_le_mul_of_nonneg_right D.m_mem.2
      (show 0 ≤ D.logB + 1 by linarith)]
  have size : (D.r : ℝ) ≤ remaining D + (D.m : ℝ) := by
    exact_mod_cast (show D.r ≤ remaining D + D.m by unfold remaining; omega)
  have pos : 0 < D.logB := by linarith
  field_simp
  linarith only [counts, size, mul_le_mul_of_nonneg_right size pos.le]

def frameLoss (D : @Data P fields) : ℝ :=
  (5 + 1 / D.logB) * (D.f * D.a * D.logB ^ 3) + 11 * (D.f * D.a * D.logB ^ 2)

def exchangesCost (D : @Data P fields) (direction : ℝ) : ℝ :=
  10 * D.m * D.x₁ + remaining D * (4 * allowance D + 2 * D.x₁ - direction)

theorem frame_budget (hl : 45 ≤ D.logB) (direction : ℝ) :
    5 * scale D / 2 + D.r * allowance D + exchangesCost D direction ≤
      (frameLoss D - D.m * remaining D * direction) / (D.m : ℝ) := by
  obtain ⟨hx, hr, hsq⟩ := scales D hl
  have hm : 0 < (D.m : ℝ) := (exp_pos _).trans_le D.m_mem.1
  have hm1 : 1 ≤ D.m := Nat.succ_le_of_lt (Nat.cast_pos.mp hm)
  have hk : 0 < (remaining D : ℝ) := by
    exact_mod_cast (show 0 < remaining D by unfold remaining; omega)
  have hkr : (remaining D : ℝ) ≤ D.r := by
    exact_mod_cast (show remaining D ≤ D.r by unfold remaining; omega)
  have hmr : (D.m : ℝ) ≤ D.r := by exact_mod_cast (show D.m ≤ D.r by omega)
  have hlog : 0 < D.logB := by linarith
  have hb : 0 < D.b := exp_pos _
  have price : 0 ≤ allowance D := by unfold allowance; positivity
  have full : (D.m : ℝ) * remaining D * allowance D = D.f * D.a * D.logB ^ 3 := by
    unfold allowance
    field_simp
  have projected : (D.r : ℝ) * allowance D * D.m ≤
      (1 + 1 / D.logB) * (D.f * D.a * D.logB ^ 3) := by
    rw [← full]
    linarith only [mul_le_mul_of_nonneg_right (residual_rank hl)
      (show 0 ≤ allowance D * D.m by positivity)]
  have arch : 5 * scale D / 2 * D.m ≤ 10 * (D.f * D.a * D.logB ^ 2) := by
    rw [Data.cast_a, scale]
    linarith only [mul_le_mul_of_nonneg_right hsq
      (show 0 ≤ (D.f : ℝ) * D.b * D.logB ^ 2 by positivity)]
  have signs : (10 * D.m * D.x₁ + remaining D * (2 * D.x₁)) * D.m ≤
      D.f * D.a * D.logB ^ 2 := by
    have room := Ratios.budget D hl
    push_cast at room
    have pos : 0 < D.x₁ := exp_pos _
    have one : (1 : ℝ) ≤ D.m := by exact_mod_cast hm1
    have enough : (10 * D.m * D.x₁ + remaining D * (2 * D.x₁)) * D.m ≤ 2 * D.b := by
      have small : 10 * D.m + (remaining D : ℝ) * 2 ≤ 20 * D.m * D.r := by
        linarith only [hmr, hkr, mul_le_mul_of_nonneg_right one (Nat.cast_nonneg D.r),
          Nat.cast_nonneg (α := ℝ) D.r]
      linarith only [room, mul_le_mul_of_nonneg_right small
        (show 0 ≤ (D.m : ℝ) * D.x₁ by positivity)]
    have hf : (1 : ℝ) ≤ D.f := by exact_mod_cast (show 1 ≤ D.f from Fintype.card_pos)
    have sq : 2 ≤ D.logB ^ 2 := by nlinarith
    rw [Data.cast_a]
    refine enough.trans ?_
    calc
      _ = 1 * (1 * D.b) * 2 := by ring
      _ ≤ _ := by gcongr
  rw [le_div_iff₀ hm]
  unfold exchangesCost frameLoss
  linarith only [full, projected, arch, signs]

def GluedOperators.tight (d : GluedOperators D a base det direction) (hl : 45 ≤ D.logB) :
    Operators a base det (5 * scale D / 2) D.r (allowance D) (exchangesCost D direction) where
  atTwist := d.atTwist
  gram := d.gram
  ρ := d.ρ
  regular := d.regular
  faithful := d.faithful
  paired := d.paired
  energy σ := d.frame.energyAt hl σ le_rfl
  β := d.β
  total := d.total
  clearing v := (d.projection v).clearing
  inverse := d.exchanges.height

theorem GluedOperators.height (d : GluedOperators D a base det direction) (hl : 45 ≤ D.logB) :
    valuations.Height (fun v => det base / det (a.choose v))
      (t * ((frameLoss D - D.m * remaining D * direction) / (D.m : ℝ))) :=
  increase ((d.tight hl).compression.height (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (frame_budget hl direction) (Nat.cast_nonneg _))

end Inequality.Adic.Comparison
end
