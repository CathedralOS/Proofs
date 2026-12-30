import AdaptiveFamily

noncomputable section
namespace Inequality.Adaptive
open New Real Module Finset Adic Adic.Ratios Threshold

variable {s t : ℕ} {W : System s t} {f : Family t} {P : Parameters}
  {fields : Construction.Fields} {D : @Data P fields}

-- Keep the five allowances earned by the three exchanges. The generic
-- comparison adapter would add one more and a term for exceptional primes.
def operators {a : Pairing f} {base : f.Twist} {det : f.Twist → ℂ} {direction : ℝ}
    (d : Hecke.Operators D a base det direction) (hl : 45 ≤ D.logB) :
    Comparison.Operators a base det (growth D) D.r (allowance D)
      (remaining D * (5 * allowance D - direction)) where
  atTwist := d.atTwist
  gram := d.gram
  ρ := d.ρ
  regular := d.regular
  faithful := d.faithful
  paired := d.paired
  energy := d.energy
  β := d.β
  total := d.total
  clearing := d.clearing
  inverse := d.exchanges.five hl

theorem eightUnits (D : @Data P fields) (hl : 45 ≤ D.logB) (direction : ℝ) :
    growth D + D.r * allowance D + remaining D * (5 * allowance D - direction) ≤
    (8 * (D.f * D.a * D.logB ^ 3) - D.m * remaining D * direction) / (D.m : ℝ) := by
  obtain ⟨_, hr, _⟩ := scales D hl
  have hm : 0 < (D.m : ℝ) := (exp_pos _).trans_le D.m_mem.1
  have hk : 0 < (remaining D : ℝ) := by
    exact_mod_cast (show 0 < remaining D by unfold remaining; omega)
  have hcost : (D.m : ℝ) * remaining D * allowance D = D.f * D.a * D.logB ^ 3 := by
    unfold allowance
    field_simp
  have old := nineUnits D hl direction
  have hx : 0 < D.x₁ := exp_pos _
  rw [le_div_iff₀ hm] at old ⊢
  linarith only [old, hcost, show 0 ≤ D.m * D.x₁ * D.m by positivity]

def tight (d : Hecke.SystemData D W f) (hl : 45 ≤ D.logB) :
    Ratios.Bounds W f D.m (5 * D.r) D.b D.x₁ (8 * (D.f * D.a * D.logB ^ 3)) where
  toPairing := d.toPairing
  positive := d.positive
  injective := d.injective
  fixed := d.fixed
  short := d.short
  turn := d.turn
  factor := d.factor
  lifts := {
    base := d.base
    det := d.det
    chain := d.chain
    factor := d.volume
    single := by
      intro j hj
      apply increase ((operators (d.operators j hj) hl).compression.height (Nat.cast_nonneg _))
      rw [d.main]
      exact mul_le_mul_of_nonneg_left (eightUnits D hl d.direction) (Nat.cast_nonneg _) }

theorem space (D : @Data P fields) (hl : 45 ≤ D.logB) :
    precision D * exp (precision D) ^ 2 ≤ D.b ^ 2 := by
  refine (mul_le_mul_of_nonneg_right
    (show precision D ≤ exp (precision D) by linarith [add_one_le_exp (precision D)])
    (sq_nonneg _)).trans ?_
  rw [sq, sq, Data.b, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  unfold precision
  linarith [D.logX₁_le_logB]

theorem payment (hl : 45 ≤ D.logB) {e : ℝ} (hb : 2 * D.b ≤ e) :
    5 * e + 8 * e + 2 * D.b + 2 * (2 * precision D + 4) * e ≤
    (1 - 4 / exp (precision D) ^ 2) * ((4 * precision D + 23) * e) := by
  have ph := Threshold.large D hl
  have he : 0 ≤ e := by linarith [show 0 < D.b from exp_pos _]
  have reserve : 4 * precision D + 22 ≤
      (1 - 4 / exp (precision D) ^ 2) * (4 * precision D + 23) := by
    have paid : 4 * (4 * precision D + 23) ≤ exp (precision D) ^ 2 := by
      nlinarith [add_one_le_exp (precision D)]
    field_simp
    linarith only [paid]
  linarith only [hb, mul_le_mul_of_nonneg_right reserve he]

theorem estimate (inputs : Hecke.Inputs D W f) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ (4 * precision D + 23) * (D.f * D.a * D.logB ^ 3) := by
  have big : 46 ≤ D.b := by linarith [show D.logB + 1 ≤ D.b from add_one_le_exp _]
  have hp := Threshold.large D hl
  let e := D.f * D.a * D.logB ^ 3
  have hb : 2 * D.b ≤ e := Projection.twoUnits fields D hl
  have he : 0 ≤ e := by linarith
  have pp : 0 ≤ precision D := by linarith
  cases inputs with
  | intro action d full primes vectors estimates system =>
    have hm : 0 < (D.m : ℝ) := (exp_pos _).trans_le D.m_mem.1
    have bounds := (tight system hl).estimates hm.ne' (exp_pos _).le (Ratios.budget D hl)
    have short := Short.Estimates.spanning (d := d) (a := vectors) D hl action.injective primes
      estimates (Short.five D hl)
    have witness := (action.localData (by linarith)).witness (by linarith)
    obtain ⟨ht, u, card, many⟩ := Adaptive.family (by linarith : 2 ≤ D.b)
      (by linarith : 45 ≤ precision D) (space D hl) witness
    have cost := Transported.joint_cost ℝ (· ≤ ·) (· * ·) 0 (fun _ _ _ => le_trans)
      (fun _ _ _ ha h => mul_le_mul_of_nonneg_left h ha)
      (fun _ _ _ => mul_le_mul_of_nonneg_right) (fun a b c => (mul_assoc a b c).symm.le)
      u.card d.full _ _ e (by positivity) he (Nat.cast_le.mpr full.le) card
    refine Covolume.compareFamily (W := f.system W) (L := precision D) (by linarith)
      (show 0 ≤ 5 * e by positivity) ht (completion D hl) short (bounds.bounds d) u many
      (Divisibility.fullIndex d.data) ?_ (by positivity) (payment hl hb)
    change 2 * (u.card * (d.full * e)) ≤ _
    linarith only [cost]

end Inequality.Adaptive
end
