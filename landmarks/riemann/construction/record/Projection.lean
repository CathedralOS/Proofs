noncomputable section
open New Estimate Filter

namespace Projection

/-- Discard the number-field witnesses, retaining their exact counts. -/
def project {P : Parameters} (D : Data P) : Scales P where
  m := D.m
  r := D.r
  towerExp := D.towerExp
  natX := D.natX
  natX₁ := D.natX₁
  natB := D.natB
  logX := D.logX
  logX₁ := D.logX₁
  logB := D.logB
  exp_logX := D.exp_logX
  exp_logX₁ := D.exp_logX₁
  exp_logB := D.exp_logB
  mul_log_logB_le_logX := D.mul_log_logB_le_logX
  logX_le_logX₁ := D.logX_le_logX₁
  logX₁_le_logB := D.logX₁_le_logB
  log_logX₁_le_log_logB := D.log_logX₁_le_log_logB
  m_mem := D.m_mem
  r_mem := D.r_mem
  exists_m_eq_two_pow := D.exists_m_eq_two_pow
  exists_r_eq_three_pow := D.exists_r_eq_three_pow
  towerExp_le := D.towerExp_le
  dvd_natB := D.dvd_natB
  countB := D.bPlaces.card
  towerDeg_le_card_bPlaces_mul := D.towerDeg_le_card_bPlaces_mul

def Realized : Admissible := fun P d => ∃ D : Data P, project D = d

theorem available (supply : Supply) : Existence Realized := by
  intro P ε hε hε_lt
  filter_upwards [supply P hε hε_lt] with x hx
  obtain ⟨D, conditions⟩ := hx
  exact ⟨project D, ⟨D, rfl⟩, conditions⟩

theorem remainder {P : Parameters} (D : Data P) :
    (project D).totalRemainder = D.totalRemainder := by
  rw [D.totalRemainder_eq, D.card_aPlaces]
  rfl

theorem population {P : Parameters} (D : Data P) : (project D).f = D.f := by
  rw [D.f_eq_card_aPlaces_mul, D.card_aPlaces]
  rfl

theorem starBound (bound : Main) : Star Realized := by
  rintro P d ⟨D, rfl⟩
  rw [remainder, population]
  exact bound D

end Projection
end
