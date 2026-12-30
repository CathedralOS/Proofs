noncomputable section
namespace Inequality.Covolume
open Matrix Real Finset New
open scoped ComplexOrder
variable {s t : ℕ} {W : System s t} {b x loss unit : ℝ}
  {d : Divisibility.Data W unit} {n m : ℕ} {y : Fin n → Vec t} {z : Fin m → Vec t}

-- Forget the actual index matrices only after clearing both sides of the
-- pairing at the selected prime and its conjugate.
theorem Twists.scaled_height (a : Twists d) (hz : ∀ i, z i ∈ a.auxiliary)
    {δ : ℝ} (index : W.places.Index y δ) :
    a.norms.Height (a.scale ^ m * a.twisted y z) (2 * δ) := by
  rw [d.model] at index
  obtain ⟨e, _, total, carries⟩ := index
  refine ⟨1, 0, fun p => 2 * (e p * log p), one_ne_zero, by simp, fun v => ?_, fun S hp => ?_⟩
  · rw [one_mul, Pi.mul_apply, Pi.pow_apply]
    apply a.at_prime v hz (carries v)
    have left : (d.place (a.conjugate v)).Carries y (e (W.places.prime (a.conjugate v))) :=
      carries (a.conjugate v)
    exact (congrArg e (a.same v)) ▸ left
  · rw [zero_add, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (total S hp) zero_le_two

structure Bounds (d : Divisibility.Data W unit) (b x loss : ℝ) extends Twists d where
  positive : W.matrix.PosDef
  injective : Function.Injective W.lift
  fixed : ∀ (σ : ℂ ≃+* ℂ) i j, σ (W.matrix i j) = W.matrix i j
  short : ∀ v ∈ auxiliary, ∀ σ, W.size v σ ≤ exp (2 * x ^ 2 * b ^ 2)
  denominator : toTwists.norms.Height toTwists.scale⁻¹ b
  volume : toTwists.norms.Height toTwists.ratio (t * (b + loss - W.main))

theorem Bounds.height (a : Bounds d b x loss) (hz : ∀ i, z i ∈ a.auxiliary)
    (card : t = n + m) {δ : ℝ} (index : W.places.Index y δ) :
    a.norms.Height (fun _ => gram W (Sum.elim y z))
      (m * b + 2 * δ + t * (b + loss - W.main)) := by
  have ne (v : W.places.Place) : a.scale v ≠ 0 := by
    simp [Twists.scale, a.nonzero v]
  refine Transported.recover_height (W.places.Place → ℂ) ℝ (· * ·) (· + ·)
    (· = ·) a.norms.Height a.norms.multiply (fun _ _ _ eq cost => eq ▸ cost)
    (fun u v w eq t => by rw [← mul_assoc, eq]) 1 one_mul
    (a.scale ^ m) (a.scale⁻¹ ^ m) (a.twisted y z) a.ratio _ _ _ _ ?_ ?_
    (a.scaled_height hz index) (a.norms.power a.denominator m) a.volume
  · funext v
    simp [ne v, inv_pow]
  · funext v
    exact volume_change W (Sum.elim y z) (by simp [card]) (a.form v) (a.nonsingular v)

theorem long (a : Bounds d b x loss) (hb : 0 < b) (room : 4 * (2 * x ^ 2 + b⁻¹) ≤ b)
    (charges : 2 * b ≤ loss) {δ c : ℝ} (independent : LinearIndependent ℂ y)
    (many : (1 - 4 / b ^ 2) * t ≤ n) (index : W.places.Index y δ) (small : W.Covolume y c) :
    t * (W.main - 2 * loss) ≤ c + 2 * δ := by
  obtain ⟨m, z, hz, full, dimension⟩ := exists_extend_basis_of_span_eq_top independent a.span
  have card : t = n + m := by simpa [Vec] using dimension
  have cost := completion_cost hb room many card
  have arch := complete W a.fixed small (fun i => a.short _ (hz i))
  have h := a.norms.lower (nonzero W a.positive a.injective full) arch (a.height hz card index)
  have pay := mul_le_mul_of_nonneg_left charges (Nat.cast_nonneg (α := ℝ) t)
  linarith only [h, cost, pay]

end Inequality.Covolume
end
