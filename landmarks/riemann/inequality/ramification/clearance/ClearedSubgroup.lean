import SupportedMatrices

noncomputable section
namespace Inequality.Divisibility.Colength
open Finset

variable {r : Rates} {x a : ℂ}

theorem Cleared.scale (h : Cleared r x) (ha : IsIntegral ℤ a) : Cleared r (a * x) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, by rw [mul_left_comm]; exact ha.mul he⟩

private theorem denominator_integral (r : Rates) (e : ℕ → ℕ) :
    IsIntegral ℤ (∏ p ∈ r.support, (p : ℂ) ^ e p) := by
  have nat : (∏ p ∈ r.support, (p : ℂ) ^ e p) = ↑(∏ p ∈ r.support, p ^ e p) := by
    norm_cast
  rw [nat]
  exact isIntegral_natCast _

/-- Denominator exponents can be added when summing two values. -/
def clearedValues (r : Rates) : AddSubgroup ℂ where
  carrier := {x | Cleared r x}
  zero_mem' := ⟨0, by rw [mul_zero]; exact isIntegral_zero⟩
  neg_mem' := by
    rintro x ⟨e, he⟩
    exact ⟨e, by rw [mul_neg]; exact he.neg⟩
  add_mem' := by
    rintro x y ⟨e, hx⟩ ⟨f, hy⟩
    refine ⟨fun p => e p + f p, ?_⟩
    simp only [pow_add, prod_mul_distrib]
    let a := ∏ p ∈ r.support, (p : ℂ) ^ e p
    let b := ∏ p ∈ r.support, (p : ℂ) ^ f p
    rw [show a * b * (x + y) = b * (a * x) + a * (b * y) by ring]
    exact ((denominator_integral r f).mul hx).add ((denominator_integral r e).mul hy)

end Inequality.Divisibility.Colength
end
