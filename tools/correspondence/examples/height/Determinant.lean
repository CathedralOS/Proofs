noncomputable section
namespace Determinant
open Matrix Real Inequality.Covolume

variable {V : Type} {prime : V → ℕ} {t n m : ℕ} {b x loss main c δ : ℝ}

abbrev Form (t : ℕ) := Matrix (Fin t) (Fin t) ℂ

def gram (G C : Form t) := (Cᴴ * G * C).det

/-- The change of volume also holds for a singular family C. -/
theorem change (G H C : Form t) (h : H.det ≠ 0) :
    gram H C * (G.det / H.det) = gram G C := by
  simp only [gram, det_mul]
  field_simp

/-- Use the same prime costs at every place above a prime. Here the local
estimate is an input, before summation or applying the product formula. -/
structure Local (L : Valuations V prime) (G C : Form t) (m : ℕ) (b loss main δ : ℝ) where
  form : V → Form t
  nonsingular : ∀ v, (form v).det ≠ 0
  scale : V → ℂ
  nonzero : ∀ v, scale v ≠ 0
  cost : ℕ → ℝ
  total : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → ∑ p ∈ S, cost p * log p ≤ δ
  finite : ∀ v, L.value v (scale v ^ m * gram (form v) C) ≤
    exp (2 * (cost (prime v) * log (prime v)))
  denominator : L.Height scale⁻¹ b
  volume : L.Height (fun v => G.det / (form v).det) (t * (b + loss - main))

variable {L : Valuations V prime} {G C : Form t}

theorem scaled (a : Local L G C m b loss main δ) :
    L.Height (a.scale ^ m * fun v => gram (a.form v) C) (2 * δ) := by
  refine ⟨1, 0, fun p => 2 * (a.cost p * log p), one_ne_zero, by simp, ?_, ?_⟩
  · intro v
    rw [one_mul, Pi.mul_apply, Pi.pow_apply]
    exact a.finite v
  · intro S hp
    rw [zero_add, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (a.total S hp) zero_le_two

theorem nonzero (g : G.det ≠ 0) (basis : C.det ≠ 0) : gram G C ≠ 0 := by
  simp [gram, det_mul, det_conjTranspose, g, basis]

/-- A single loss cannot be inferred from the final arithmetic alone.
Take b = 2, loss = 4, main = 6 and no missing vectors or index cost. -/
theorem single_loss_fails :
    ∃ (n m t : ℕ) (b x loss main c δ : ℝ),
      0 < b ∧ 4 * (2 * x ^ 2 + b⁻¹) ≤ b ∧ 2 * b ≤ loss ∧
      (1 - 4 / b ^ 2) * t ≤ n ∧ t = n + m ∧
      0 ≤ (c + m * (2 * x ^ 2 * b ^ 2)) + (m * b + 2 * δ + t * (b + loss - main)) ∧
      ¬ t * (main - loss) ≤ c + 2 * δ := by
  refine ⟨1, 0, 1, 2, 0, 4, 6, 0, 0, ?_⟩
  norm_num

end Determinant
end
