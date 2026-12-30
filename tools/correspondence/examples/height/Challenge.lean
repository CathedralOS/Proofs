-- The runner checks this caller first with the handwritten recovery lemma
-- and again with the proof reconstructed from the saved Omega module.
noncomputable section
namespace HeightTrial
open Determinant Inequality.Covolume Real

variable {V : Type} {prime : V → ℕ} {t n m : ℕ} {b x loss main c δ : ℝ}
  {L : Valuations V prime} {G C : Form t}

theorem height (a : Local L G C m b loss main δ) :
    L.Height (fun _ => gram G C) (m * b + 2 * δ + t * (b + loss - main)) := by
  refine @Determinant.recover (V → ℂ) ℝ (· * ·) (· + ·) (· = ·) L.Height L.multiply
    (fun _ _ _ h cost => h ▸ cost) (fun _ _ _ h _ => by rw [← mul_assoc, h]) 1 one_mul
    (a.scale ^ m) (a.scale⁻¹ ^ m) (fun v => gram (a.form v) C)
    (fun v => G.det / (a.form v).det) _ _ _ _ ?_ ?_
    (scaled a) (L.power a.denominator m) a.volume
  · funext v
    simp [a.nonzero v, inv_pow]
  · funext v
    exact Determinant.change G (a.form v) C (a.nonsingular v)

theorem bound (a : Local L G C m b loss main δ)
    (metric : G.det ≠ 0) (basis : C.det ≠ 0)
    (arch : ∀ σ : ℂ ≃+* ℂ, ‖σ (gram G C)‖ ≤ exp (c + m * (2 * x ^ 2 * b ^ 2)))
    (hb : 0 < b) (room : 4 * (2 * x ^ 2 + b⁻¹) ≤ b) (charges : 2 * b ≤ loss)
    (many : (1 - 4 / b ^ 2) * t ≤ n) (card : t = n + m) :
    t * (main - 2 * loss) ≤ c + 2 * δ := by
  have h := L.lower (Determinant.nonzero metric basis) arch (height a)
  have cost := completion_cost hb room many card
  have pay := mul_le_mul_of_nonneg_left charges (Nat.cast_nonneg (α := ℝ) t)
  linarith only [h, cost, pay]

#print axioms height
#print axioms bound
end HeightTrial
end
