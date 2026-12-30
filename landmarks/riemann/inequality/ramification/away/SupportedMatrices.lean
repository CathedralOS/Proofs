import IntegralProbes

noncomputable section
namespace Inequality.Divisibility.Colength
open Finset Matrix Adic

variable {s t : ℕ} (L : AddSubgroup (Vec s)) [Module.Finite ℤ L] [Module.Free ℤ L]
    (W : System s t) (f : Adic.Family t) (r : Rates) (full : ℕ)
    (raw : W.G → (Vec s →ₗ[ℂ] Vec t))

/-- Tests and clearance outside the rate support. No uniform bound
    on the powers in the denominators is needed. -/
structure Away where
  tests : f.Twist → Set (Vec t →ₗ[ℂ] ℂ)
  detect : ∀ v, prime v ∉ r.support → ∀ ξ, (prime v).Coprime (f.level ξ) →
    ∀ y, (∀ φ ∈ tests ξ, value v (φ y) ≤ 1) → y ∈ f.atTwist v ξ
  clear : ∀ i g ξ, ∀ φ ∈ tests ξ, Cleared r (φ (raw g (columns L i)))

variable {L W f r full raw}

/-- For all other primes, use the identity and spend nothing. -/
def identityCertificate (h : Away L W f r raw) (v : Adic.Place) (hv : prime v ∉ r.support) :
    Certificate v L W f r full raw where
  tests := h.tests
  detect := h.detect v hv
  j := 0
  small := by
    rw [Nat.cast_zero]
    exact mul_nonneg (r.nonnegative _) (Nat.cast_nonneg _)
  A := 1
  cost := by simp
  rows := by
    intro i g ξ _ φ member
    have rates := sub_eq_zero.mp (r.outside (prime v) v.below.property hv)
    rw [rates, sub_self, Real.rpow_zero]
    have row : (∑ k, (((1 : Matrix (Fin (Module.finrank ℤ L))
        (Fin (Module.finrank ℤ L)) (integers v)) i k : integers v) : ℂ) • columns L k) =
        columns L i := by
      simp [Matrix.one_apply, apply_ite (Subtype.val : integers v → ℂ), ite_smul]
    rw [row]
    exact outside v hv (h.clear i g ξ φ member)

/-- A direct argument to the certificate field of Arithmetic.Presented.intro. -/
def certificates (h : Away L W f r raw)
    (inside : ∀ v, prime v ∈ r.support → Certificate v L W f r full raw)
    (v : Adic.Place) : Certificate v L W f r full raw := by
  classical
  exact if hv : prime v ∈ r.support then inside v hv else identityCertificate h v hv

end Inequality.Divisibility.Colength
end
