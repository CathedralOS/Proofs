noncomputable section
open New Estimate Construction
namespace Projection

variable [F : Fields]

/-- Complete all fields while preserving the exact projection, including
the cardinality of the same set used to assign weights. -/
theorem realize (P : Parameters) (D : Scales P) (h : Support F.context P D) :
    Realized P D := by
  obtain ⟨hconst, -, T, count, classes, sparse, levels⟩ := h
  obtain ⟨c, classify⟩ := Fields.classify P D.towerExp
  obtain ⟨p, q, N, hpq, same, hp, hq, hN, hmod, hlog, a, b, hab⟩ :=
    levels _ (F.range P D.towerExp) c
  obtain ⟨α, hα⟩ := classify hp.prime hq.prime hp.modEq_one hq.modEq_one same
  obtain ⟨i, hi, hstar⟩ := F.imaginary P D.towerExp
  have hβ : (a + b * i) * star (a + b * i) = (N : F.extension P D.towerExp) := by
    simp only [← hab, star_add, star_mul, hstar, star_natCast, Nat.cast_add, Nat.cast_pow]
    linear_combination -(b : F.extension P D.towerExp) ^ 2 * hi
  have primes : ∀ j : Fin 2, P.IsPrincipalLevelPrime D.towerExp D.logB (![p, q] j) :=
    Fin.forall_fin_two.2 ⟨hp, hq⟩
  let data : Data P :=
    { natX := D.natX, natX₁ := D.natX₁, natB := D.natB
      logX := D.logX, logX₁ := D.logX₁, logB := D.logB
      exp_logX := D.exp_logX, exp_logX₁ := D.exp_logX₁, exp_logB := D.exp_logB
      constantBound_le := hconst
      mul_log_logB_le_logX := D.mul_log_logB_le_logX
      logX_le_logX₁ := D.logX_le_logX₁
      logX₁_le_logB := D.logX₁_le_logB
      log_logX₁_le_log_logB := D.log_logX₁_le_log_logB
      m := D.m, r := D.r, towerExp := D.towerExp, m_mem := D.m_mem, r_mem := D.r_mem
      exists_m_eq_two_pow := D.exists_m_eq_two_pow, exists_r_eq_three_pow := D.exists_r_eq_three_pow
      towerExp_le := D.towerExp_le, dvd_natB := D.dvd_natB
      bPlaces := T, placeClass_of_mem_bPlaces := classes, sparse := sparse
      towerDeg_le_card_bPlaces_mul := by rw [← count]; exact D.towerDeg_le_card_bPlaces_mul
      weight := fun τ => if τ ∈ T then D.natB else D.a / D.natX₁
      weight_eq := fun _ => rfl
      levelPrime := ![p, q]
      levelPrime_prime := fun j => (primes j).prime
      levelPrime_modEq_one_q₂_sq := fun j => (primes j).modEq_one
      levelPrime_injective := Matrix.injective_pair_iff_ne.2 hpq
      levelPrime_mem := fun j => (primes j).mem_Icc
      piMBar := α, piMBar_mul_star := hα
      N, N_prime := hN, N_modEq_one_q₂_sq := hmod, log_N_mem := hlog
      piN := a + b * i, piN_mul_star := hβ }
  refine ⟨data, ?_⟩
  cases D
  simp only [data, project] at *
  congr
  exact count.symm

/-- Supply the entire record with the same integer and least-choice obligations. -/
theorem supplied : Supply := by
  intro P ε hε hε_lt
  filter_upwards [Construction.available F.context P hε hε_lt] with x hx
  obtain ⟨D, support, conditions⟩ := hx
  obtain ⟨E, rfl⟩ := realize P D support
  exact ⟨E, conditions⟩

theorem joint (bound : Main) : Existence Realized ∧ Star Realized :=
  ⟨available supplied, starBound bound⟩

end Projection
end
