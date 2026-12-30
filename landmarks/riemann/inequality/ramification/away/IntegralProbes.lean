import LatticeProbes
import Mathlib.RingTheory.Valuation.ValuationSubring

noncomputable section
namespace Inequality.Divisibility.Colength
open Finset Adic

theorem integral_bound (v : Adic.Place) {x : ℂ} (h : IsIntegral ℤ x) : value v x ≤ 1 := by
  have cover : ∀ y : ℂ, y ∈ integers v ∨ y⁻¹ ∈ integers v := by
    intro y
    change value v y ≤ 1 ∨ value v (y⁻¹) ≤ 1
    rw [map_inv₀]
    exact (le_total (value v y) 1).imp_right inv_le_one_of_one_le₀
  let O := ValuationSubring.ofSubring (integers v) cover
  have mem : IsIntegral O x := h.tower_top
  obtain ⟨y, rfl⟩ := (isIntegrallyClosed_iff ℂ).mp (inferInstance : IsIntegrallyClosed O) mem
  exact y.property

/-- Each value may have its own denominator. Only its prime support is fixed. -/
def Cleared (r : Rates) (x : ℂ) : Prop :=
  ∃ e : ℕ → ℕ, IsIntegral ℤ ((∏ p ∈ r.support, (p : ℂ) ^ e p) * x)

theorem outside {r : Rates} (v : Adic.Place) (away : prime v ∉ r.support)
    {x : ℂ} (h : Cleared r x) : value v x ≤ 1 := by
  obtain ⟨e, he⟩ := h
  have one : ∀ p ∈ r.support, value v ((p : ℂ) ^ e p) = 1 := by
    intro p hp
    rw [map_pow, Adic.away v p (r.primes p hp) (by rintro rfl; contradiction), one_pow]
  have bound := integral_bound v he
  rwa [map_mul, map_prod, prod_eq_one one, one_mul] at bound

end Inequality.Divisibility.Colength
end
