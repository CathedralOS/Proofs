
namespace Remainder

theorem primeNumber : Estimate.WeightedPNT := by
  apply weighted
  · exact @New.eventually_abs_le_inv_pow_of_transform
  · exact @New.eventually_norm_logDeriv_entireL_le
  · exact @New.integral_primeRemainder
  · exact @New.ofReal_re_logDerivMean_one

end Remainder

example : Estimate.WeightedPNT := Remainder.primeNumber
#print axioms Remainder.primeNumber
