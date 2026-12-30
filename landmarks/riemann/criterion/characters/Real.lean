/-- The weighted L-series and pole term are both real along (1,∞).
Continuity of the difference suffices at the endpoint. -/
lemma ofReal_re_logDerivMean_one (hd : d ≠ 2) (h_cop : q.Coprime d) :
    ((logDerivMean d q 1).re : ℂ) = logDerivMean d q 1 := by
  have hlim : Tendsto (fun x : ℝ => logDerivMean d q x) (𝓝[>] 1) (𝓝 (logDerivMean d q 1)) := by
    have h := (analyticAt_logDerivMean_of_one_le_re d q (s := 1) (by simp)).continuousAt
    exact h.tendsto.comp (by simpa using
      (Complex.continuous_ofReal.continuousWithinAt (x := 1) (s := Set.Ioi 1)).tendsto)
  apply tendsto_nhds_unique_of_eventuallyEq
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Complex.continuous_re.continuousAt.tendsto.comp hlim)) hlim
  filter_upwards [self_mem_nhdsWithin] with x hx
  have series : LSeries (fun n => lambdaKResidueClass d q n) x =
      ((∑' n : ℕ, lambdaKResidueClass d q n / (n : ℝ) ^ x : ℝ) : ℂ) := by
    rw [LSeries, ofReal_tsum]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [lambdaKResidueClass]
    · rw [LSeries.term_of_ne_zero hn, ofReal_div, ofReal_cpow n.cast_nonneg, ofReal_natCast]
  have value := (eq_sub_of_add_eq' (LSeries_lambdaKResidueClass_eq_add_logDerivMean
    hd h_cop (s := x) hx).symm)
  change ((logDerivMean d q x).re : ℂ) = logDerivMean d q x
  rw [value, series, ← ofReal_natCast, ← ofReal_one, ← ofReal_sub, ← ofReal_mul,
    ← ofReal_div, ← ofReal_sub, ofReal_re]
