namespace TwistControls
open New

/-- Take the principal character at q = 1, which is coprime to 2. -/
theorem needOdd : quadTwist (1 : DirichletCharacter ℂ 1) 2 = 1 := by
  have h : chiK 2 = 1 := by
    refine MulChar.ext fun a => ?_
    rw [MulChar.one_apply_coe]
    exact quadraticChar_eq_one_of_char_two (ZMod.ringChar_zmod_n 2) (Units.ne_zero a)
  simp only [quadTwist, h, MulChar.ringHomComp_one, map_one, mul_one]

/-- Even when d is odd, cancellation is possible at level q = d. -/
theorem needCoprime (d : ℕ) [Fact d.Prime] :
    quadTwist ((chiK d).ringHomComp (algebraMap ℤ ℂ)) d = 1 := by
  have quadratic : (chiK d).IsQuadratic := quadraticChar_isQuadratic _
  have square := (quadratic.comp (algebraMap ℤ ℂ)).sq_eq_one
  rw [pow_two] at square
  rw [quadTwist, ← map_mul, square, map_one]

end TwistControls

open Lean in
run_cmd do
  for (source, dependency) in [
      (``New.ofReal_re_logDerivMean_one, ``New.LSeries_lambdaKResidueClass_eq_add_logDerivMean),
      (``New.ofReal_re_logDerivMean_one, ``New.analyticAt_logDerivMean_of_one_le_re),
      (``New.LSeries_lambdaKResidueClass_eq_add_logDerivMean, ``New.quadTwist_ne_one),
      (``New.LSeries_lambdaKResidueClass_eq_add_logDerivMean, ``New.weighted_average),
      (``New.LSeries_lambdaKResidueClass_eq_add_logDerivMean, ``New.LSeriesHasSum_mul_vonMangoldt),
      (``New.quadTwist_ne_one, ``New.common_witness),
      (``New.common_witness, ``Transported.negative_value),
      (``New.quadTwist_ne_one, ``Transported.exclude_fixed),
      (``New.weighted_average, ``Transported.weighted_contrast),
      (``Transported.weighted_contrast, ``Transported.contrast),
      (``Transported.weighted_contrast, ``Transported.term),
      (``Transported.weighted_contrast, ``Transported.weight),
      (``Transported.weighted_contrast, ``Transported.difference)] do
    let some body := (← getConstInfo source).value? (allowOpaque := true)
      | throwError "Missing body for {source}"
    unless body.getUsedConstantsAsSet.contains dependency do
      throwError "Missing proof dependency from {source} to {dependency}"
