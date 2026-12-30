import SupportedMatrices

namespace Inequality.Divisibility.Colength
open Lean Finset Adic

/-- No prime may silently disappear from the denominator support. -/
theorem inverse_iff (r : Rates) {p : ℕ} (hp : p.Prime) :
    Cleared r (p : ℂ)⁻¹ ↔ p ∈ r.support := by
  constructor
  · intro h
    by_contra missing
    obtain ⟨v, eq⟩ := above p hp
    subst p
    have small := outside v missing h
    rw [map_inv₀, here, inv_inv] at small
    exact hp.one_lt.not_ge (by exact_mod_cast small)
  · intro member
    refine ⟨fun q => if p = q then 1 else 0, ?_⟩
    have ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [prod_eq_single_of_mem p member]
    · simpa [ne] using (isIntegral_one : IsIntegral ℤ (1 : ℂ))
    · intro q _ hq
      simp [Ne.symm hq]

run_cmd do
  for name in #[``integral_bound, ``outside, ``identityCertificate, ``certificates, ``inverse_iff] do
    let axioms ← collectAxioms name
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axioms}"

end Inequality.Divisibility.Colength
