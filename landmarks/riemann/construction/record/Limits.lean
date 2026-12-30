lemma a_pos : (0 : ℝ) < D.a := by rw [D.cast_a]; exact mul_pos (exp_pos _) (exp_pos _)

lemma x_le_a : D.x ≤ D.a := by
  rw [x, D.exp_logX]
  exact_mod_cast Nat.le_mul_of_pos_right D.natX (show 0 < D.natB by
    exact_mod_cast (exp_pos D.logB).trans_eq D.exp_logB)

lemma x₁_le_a : D.x₁ ≤ D.a := by
  rw [x₁, D.exp_logX₁]
  exact_mod_cast Nat.le_of_dvd (by exact_mod_cast D.a_pos)
    (dvd_of_mul_left_dvd D.q₁_mul_natX₁_dvd_a)
