import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Topology.Algebra.Module.Cardinality

noncomputable section
namespace Inequality.Adic
open Cardinal

-- A p-adic number is represented by a rational Cauchy sequence.
-- Algebraic extension does not increase this infinite cardinal.
theorem same_size (p : ℕ) [Fact p.Prime] : #ℂ = #(PadicAlgCl p) := by
  have sequences : #(ℕ → ℚ) ≤ continuum := by simp
  have upper : #ℚ_[p] ≤ continuum := by
    refine mk_quotient_le.trans ?_
    exact (mk_set_le {f : ℕ → ℚ | IsCauSeq (padicNorm p) f}).trans sequences
  rw [mk_complex]
  exact le_antisymm (continuum_le_cardinal_of_module ℚ_[p] _)
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans
      (max_le upper aleph0_le_continuum))

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

structure Place where
  below : Nat.Primes
  iso : ℂ ≃+* PadicAlgCl below

def prime (v : Place) : ℕ := v.below

theorem above (p : ℕ) (hp : p.Prime) : ∃ v, prime v = p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨e⟩ : Nonempty (ℂ ≃+* PadicAlgCl p) :=
    IsAlgClosed.ringEquiv_of_equiv_of_charZero (mk_complex ▸ cantor ℵ₀)
      (Quotient.exact (same_size p))
  exact ⟨⟨⟨p, hp⟩, e⟩, rfl⟩

def value (v : Place) : ℂ →*₀ ℝ where
  toFun x := ‖v.iso x‖
  map_one' := by simp
  map_zero' := by simp
  map_mul' x y := by simp

theorem nonneg (v : Place) (x : ℂ) : 0 ≤ value v x := norm_nonneg (v.iso x)

theorem natural (v : Place) (n : ℕ) : value v n = ‖(n : ℚ_[v.below])‖ := by
  change ‖v.iso n‖ = _
  rw [map_natCast, ← map_natCast (algebraMap ℚ_[v.below] (PadicAlgCl v.below)),
    PadicAlgCl.norm_extends]

theorem here (v : Place) : value v (prime v) = (prime v : ℝ)⁻¹ := by
  rw [natural]
  exact Padic.norm_p (p := v.below)

theorem away (v : Place) (p : ℕ) (hp : p.Prime) (h : p ≠ prime v) : value v p = 1 := by
  rw [natural, Padic.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes v.below.prop hp).mpr h.symm

def along (v : Place) (σ : ℂ ≃+* ℂ) : Place := ⟨v.below, σ.trans v.iso⟩

theorem stable (v : Place) (σ : ℂ ≃+* ℂ) :
    ∃ w, prime w = prime v ∧ ∀ x, value v (σ x) = value w x :=
  ⟨along v σ, rfl, fun _ => rfl⟩

def conjugate (v : Place) : Place := along v starRingAut

theorem star_value (v : Place) (x : ℂ) : value v (star x) = value (conjugate v) x := rfl

def integers (v : Place) : Subring ℂ where
  carrier := {x | value v x ≤ 1}
  one_mem' := (map_one (value v)).le
  zero_mem' := (map_zero (value v)).le.trans zero_le_one
  add_mem' := by
    intro x y hx hy
    change ‖v.iso (x + y)‖ ≤ 1
    rw [map_add]
    exact (PadicAlgCl.isNonarchimedean v.below _ _).trans (max_le hx hy)
  mul_mem' := by
    intro x y hx hy
    change value v (x * y) ≤ 1
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hy (nonneg v x)).trans (by simpa using hx)
  neg_mem' := by
    intro x hx
    change ‖v.iso (-x)‖ ≤ 1
    rw [map_neg, norm_neg]
    exact hx

-- The ring really is a valuation ring. In particular, row determinant
-- divisibility can be checked entirely by comparing the local values.
theorem divides_iff (v : Place) (x y : integers v) :
    x ∣ y ↔ value v y ≤ value v x := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [Subring.coe_mul, map_mul]
    exact (mul_le_mul_of_nonneg_left c.prop (nonneg v x)).trans_eq (mul_one _)
  · intro h
    by_cases hx : (x : ℂ) = 0
    · have hy : (y : ℂ) = 0 := by
        rw [hx, map_zero] at h
        have h0 : ‖v.iso y‖ = 0 := le_antisymm h (nonneg v y)
        exact (map_eq_zero_iff v.iso v.iso.injective).mp (norm_eq_zero.mp h0)
      exact (show y = 0 from Subtype.ext hy).symm ▸ dvd_zero x
    have pos : 0 < value v x := norm_pos_iff.mpr ((map_ne_zero_iff v.iso v.iso.injective).mpr hx)
    have hz : value v ((y : ℂ) / x) ≤ 1 := by
      rw [map_div₀, div_le_iff₀ pos, one_mul]
      exact h
    refine ⟨⟨_, hz⟩, Subtype.ext ?_⟩
    exact (mul_div_cancel₀ (y : ℂ) hx).symm

end Inequality.Adic
end
