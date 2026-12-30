namespace Inequality.Divisibility.Checks

-- One more power can fail even when the source attains the allowed bound.
theorem nextFails {l s : ℕ} (p : Place s l) (r : Rates) :
    ¬ (l : ℝ) ^ ((r.exponent l + 1 : ℤ) : ℝ) * (l : ℝ) ^ (r.error l - r.gain l) ≤ 1 := by
  rw [p.exponent_iff]
  exact not_le.mpr (lt_add_one _)

-- The projected shape of ShortAndEnough.indexLe_normalizedPoincare.
theorem family {s t : ℕ} {W : System s t} {unit : ℝ} (a : Data W unit)
    (T : Finset W.G) {n : ℕ} {y : Fin n → Vec t}
    (hy : ∀ i, ∃ g ∈ T, y i ∈ W.maps g '' W.integral) :
    W.places.Index y (T.card * (s : ℝ) * (2 * unit)) := by
  rw [mul_assoc]
  exact Places.union (image := fun g => W.maps g '' W.integral) T (single a) y hy

end Inequality.Divisibility.Checks
