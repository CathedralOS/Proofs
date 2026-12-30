import ActualResidues

noncomputable section
namespace Quadratic.Level
open New NumberField Real
attribute [local instance] residueClass
variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (fields cutoff))

/-- Image of the principal generator from the quadratic base. -/
def principal : E D :=
  let a : Integers P := star (@Data.piMBar P (fields cutoff) D)
  algebraMap (QuadField P.d) (E D) a.val

abbrev width : ℕ :=
  @Data.r P (fields cutoff) D + 1 - @Data.m P (fields cutoff) D

abbrev auxiliary (i : Fin 2) := @Data.levelPrime P (fields cutoff) D i

theorem norm_principal (σ : E D →+* ℂ) :
    ‖σ (principal D)‖ ^ 2 = (auxiliary D 0 : ℝ) * auxiliary D 1 := by
  let a : Integers P := star (@Data.piMBar P (fields cutoff) D)
  let φ := σ.comp (algebraMap (QuadField P.d) (E D))
  have eq : a * star a = (auxiliary D 0 : Integers P) * auxiliary D 1 := by
    unfold a
    rw [star_star, mul_comm]
    exact @Data.piMBar_mul_star P (fields cutoff) D
  have conj : φ ((star a : Integers P) : QuadField P.d) = starRingEnd ℂ (φ a) :=
    IsCMField.complexEmbedding_complexConj _ φ a
  have mapped := congrArg (fun x : Integers P => φ x) eq
  change φ ((a : QuadField P.d) * (star a : Integers P)) =
    φ ((auxiliary D 0 : QuadField P.d) * auxiliary D 1) at mapped
  rw [map_mul, conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, map_mul] at mapped
  change ‖φ a‖ ^ 2 = _
  apply Complex.ofReal_injective
  simpa using mapped

theorem large (hl : 45 ≤ @Data.logB P (fields cutoff) D) (σ : E D →+* ℂ) :
    2 * (width D : ℝ) < ‖σ (principal D)‖ := by
  let _ := fields cutoff
  have hlog : 5 * D.logX ≤ D.logB := by
    linarith only [hl, D.logX_le_logX₁, D.logX₁_le_logB]
  have hr : (D.r : ℝ) ≤ 3 * exp D.logB :=
    D.r_mem.2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hlog) (by norm_num))
  have hw : (width D : ℝ) ≤ D.r + 1 := by
    exact_mod_cast (Nat.sub_le (D.r + 1) D.m)
  have hb : 10 ≤ exp D.logB := by linarith [add_one_le_exp D.logB]
  have h10 : 2 * (width D : ℝ) < exp D.logB ^ 10 := by
    have h := pow_le_pow_right₀ (show 1 ≤ exp D.logB by linarith) (show 2 ≤ 10 by decide)
    nlinarith only [hr, hw, hb, h]
  have compare : (exp D.logB ^ 10) ^ 2 ≤ ‖σ (principal D)‖ ^ 2 := by
    rw [norm_principal, sq]
    exact mul_le_mul (D.levelPrime_mem 0).1 (D.levelPrime_mem 1).1 (by positivity)
      (Nat.cast_nonneg _)
  exact h10.trans_le (le_of_sq_le_sq compare (norm_nonneg _))

end Quadratic.Level
end
