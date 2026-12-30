noncomputable section
namespace Inequality.Covolume.Valuations
open Real Finset
variable {V : Type} {prime : V → ℕ} (L : Valuations V prime)

-- The local costs already include log p. Every finite set is tested.
def Height (f : V → ℂ) (budget : ℝ) : Prop :=
  ∃ (H : ℂ) (α : ℝ) (e : ℕ → ℝ), H ≠ 0 ∧
    (∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp α) ∧
    (∀ v, L.value v (H * f v) ≤ exp (e (prime v))) ∧
    ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → α + ∑ p ∈ S, e p ≤ budget

theorem multiply (f g : V → ℂ) (a b : ℝ) (hf : L.Height f a) (hg : L.Height g b) :
    L.Height (f * g) (a + b) := by
  obtain ⟨H,α,e,hH,arch,finite,total⟩ := hf
  obtain ⟨K,β,d,hK,inf,localBound,sum⟩ := hg
  refine ⟨H*K, α+β, e+d, mul_ne_zero hH hK, fun σ => ?_, fun v => ?_, fun S h => ?_⟩
  · rw [map_mul, norm_mul, exp_add]
    exact mul_le_mul (arch σ) (inf σ) (norm_nonneg _) (exp_nonneg _)
  · rw [Pi.mul_apply, mul_mul_mul_comm, map_mul, Pi.add_apply, exp_add]
    exact mul_le_mul (finite v) (localBound v) (L.nonneg _ _) (exp_nonneg _)
  · simp only [Pi.add_apply, sum_add_distrib]
    linarith [total S h, sum S h]

theorem power {f : V → ℂ} {a : ℝ} (hf : L.Height f a) (n : ℕ) :
    L.Height (f ^ n) (n * a) := by
  induction n with
  | zero => exact ⟨1, 0, 0, one_ne_zero, by simp, by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact L.multiply _ _ _ _ ih hf

theorem formula {x : ℂ} (hx : x ≠ 0) {α c : ℝ} {e : ℕ → ℝ}
    (arch : ∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ exp α)
    (finite : ∀ v, L.value v x ≤ exp (e (prime v)))
    (total : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → α + ∑ p ∈ S, e p ≤ c) :
    0 ≤ c := by
  obtain ⟨q,n,σ,hq,hn,eq⟩ := rational_product hx (algebraic arch)
  have inf : ‖(q : ℂ)‖ ≤ exp (n * α) := by
    rw [eq, norm_prod, exp_nat_mul, ← Fin.prod_const]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => arch (σ i)
  have fin (v : V) : L.value v q ≤ exp (n * e (prime v)) := by
    rw [eq, map_prod, exp_nat_mul, ← Fin.prod_const]
    refine prod_le_prod₀ (fun _ _ => L.nonneg _ _) fun i _ => ?_
    obtain ⟨w,hw,he⟩ := L.stable v (σ i)
    rw [he, ← hw]
    exact finite w
  obtain ⟨S,hp,h⟩ := L.rational hq (e := fun p => n * e p) inf fin
  rw [← mul_sum, ← mul_add] at h
  exact (nonneg_of_mul_nonneg_right h (Nat.cast_pos.mpr hn)).trans (total S hp)

theorem lower {x : ℂ} {a h : ℝ} (hx : x ≠ 0)
    (bound : ∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ exp h)
    (cost : L.Height (fun _ => x) a) : 0 ≤ h + a := by
  obtain ⟨H,α,e,hH,arch,finite,total⟩ := cost
  apply L.formula (mul_ne_zero hH hx) (α := α + h) _ finite
  · intro S hp
    linarith [total S hp]
  · intro σ
    rw [map_mul, norm_mul, exp_add]
    exact mul_le_mul (arch σ) (bound σ) (norm_nonneg _) (exp_nonneg _)

end Inequality.Covolume.Valuations
end
