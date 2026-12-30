namespace ResidueControls

/-- A zero denominator makes a nonzero order look invisible. -/
theorem needRegular : ¬ ∀ s : ℂ, s ≠ 0 →
    ∀ n : ℕ, (n : ℂ) / 1 / (s * (1 - s)) = 0 → n = 0 := by
  intro h
  exact Nat.one_ne_zero (h 1 one_ne_zero 1 (by simp))

/-- At zero the other factor in the denominator fails. -/
theorem needNonzero : ¬ ∀ s : ℂ, s ≠ 1 →
    ∀ n : ℕ, (n : ℂ) / 1 / (s * (1 - s)) = 0 → n = 0 := by
  intro h
  exact Nat.one_ne_zero (h 0 zero_ne_one 1 (by simp))

/-- Signed terms can cancel, unlike natural analytic orders. -/
theorem needLower : ¬ ∀ a b : ℤ, a + b = 0 → a = 0 := by
  intro h
  exact one_ne_zero (h 1 (-1) (by norm_num))

end ResidueControls
