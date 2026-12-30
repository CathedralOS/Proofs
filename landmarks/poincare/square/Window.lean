private theorem two_windows (F D : ℝ → ℝ)
    (h : ∀ y, HasDerivAt F (D y) y)
    (a b ε x : ℝ) (hε : ε ≠ 0) :
    HasDerivAt (fun y ↦ ε * (F ((y - a) / ε) - F ((y - b) / ε)))
      (D ((x - a) / ε) - D ((x - b) / ε)) x := by
  have scaled (k : ℝ) : HasDerivAt (fun y ↦ F ((y - k) / ε))
      (D ((x - k) / ε) * (1/ε)) x :=
    (h ((x - k) / ε)).comp x (((hasDerivAt_id x).sub_const k).div_const ε)
  have scale (s t : ℝ) : s - t = ε * (s * (1 / ε) - t * (1 / ε)) := by
    rw [← sub_mul, mul_left_comm, mul_one_div, div_self hε, mul_one]
  rw [scale]
  exact ((scaled a).sub (scaled b)).const_mul ε
