namespace New.Parameters

lemma totient_pow_mul {p n : ℕ} (h : p ∣ n) (k : ℕ) :
    (p ^ k * n).totient = p ^ k * n.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, Nat.totient_mul_of_dvd (h.mul_left _), ih, mul_assoc]

lemma numInfPlaces_E (P : Parameters) (s : ℕ) :
    Fintype.card (P.Φ s) = towerDeg s * P.q₀.totient := by
  change Fintype.card (ZMod (P.q₁ s))ˣ = _
  rw [ZMod.card_units_eq_totient, q₁, mul_comm, towerDeg, mul_assoc,
    totient_pow_mul (P.three_dvd_q₀.mul_left _), totient_pow_mul P.two_dvd_q₀, mul_assoc]

end New.Parameters
