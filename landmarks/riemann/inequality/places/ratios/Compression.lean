import Bounds

noncomputable section
namespace Inequality.Adic.Ratios
open Finset Real

-- Normalize the two determinant identities, then cancel the nonzero
-- untwisted/twisted ratio with the transported Omega proof.
theorem cancelCompression {z₀ z δ₀ δ ρ : ℂ} {t : ℕ}
    (base : z₀ * δ₀ ≠ 0) (nz : ρ ≠ 0) (twist : z * δ = z₀ * δ₀ * ρ ^ t) :
    z₀ / z = δ / δ₀ * ρ⁻¹ ^ t := by
  have hz := left_ne_zero_of_mul (twist.trans_ne (mul_ne_zero base (pow_ne_zero t nz)))
  refine Transported.cancel ℂ 1 (· * ·) Inv.inv Eq (· ≠ 0)
    (fun _ _ _ => Eq.trans) (fun _ _ z => congrArg (· * z)) (fun _ _ z => congrArg (z * ·))
    mul_assoc (fun x => (one_mul x).symm) mul_one (fun _ => inv_mul_cancel₀)
    _ _ (div_ne_zero (left_ne_zero_of_mul base) hz) ?_
  rw [inv_div, mul_right_comm, div_mul_div_comm, mul_comm δ z, mul_comm δ₀ z₀,
    twist, mul_div_cancel_left₀ _ base, inv_pow, mul_inv_cancel₀ (pow_ne_zero t nz)]

variable {t : ℕ} {f : Family t} {a : Pairing f} {base : f.Twist} {det : f.Twist → ℂ}
  {arch rank budget hecke : ℝ}

structure Compression (a : Pairing f) (base : f.Twist) (det : f.Twist → ℂ)
    (arch rank budget hecke : ℝ) where
  δ : f.Twist → ℂ
  ρ : f.Twist → ℂ
  β : ℕ → ℝ
  nonzero : det base * δ base ≠ 0
  regular : ∀ ξ, ρ ξ ≠ 0
  twist : ∀ ξ, det ξ * δ ξ = det base * δ base * ρ ξ ^ t
  infinite : ∀ σ : ℂ ≃+* ℂ, ‖σ (δ base)‖ ≤ exp (t * arch)
  finite : ∀ v, value v (δ (a.choose v)) ≤ exp (t * (rank * β (prime v)))
  total : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → ∑ p ∈ S, β p ≤ budget
  inverse : valuations.Height (fun v => (ρ (a.choose v))⁻¹) hecke

theorem Compression.height (d : Compression a base det arch rank budget hecke) (hr : 0 ≤ rank) :
    valuations.Height (fun v => det base / det (a.choose v))
      (t * (arch + rank * budget + hecke)) := by
  have nz := right_ne_zero_of_mul d.nonzero
  have delta : valuations.Height (fun v => d.δ (a.choose v) / d.δ base)
      (t * arch + t * (rank * budget)) := by
    refine ⟨d.δ base, t * arch, fun p => t * (rank * d.β p), nz,
      d.infinite, fun v => ?_, fun S hS => ?_⟩
    · rw [mul_div_cancel₀ _ nz]
      exact d.finite v
    · rw [← mul_sum, ← mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (d.total S hS) hr) (Nat.cast_nonneg _)) _
  have h := valuations.multiply _ _ _ _ delta (valuations.power d.inverse t)
  convert h using 1
  · funext v
    exact cancelCompression d.nonzero (d.regular _) (d.twist _)
  · ring

end Inequality.Adic.Ratios
end
