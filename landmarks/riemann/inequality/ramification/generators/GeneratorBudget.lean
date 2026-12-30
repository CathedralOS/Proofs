import OrbitHeight

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

open Levels Residues Real

def allowance (r : ℕ) : Prop :=
  let _ := Quadratic.fields cutoff
  4 ^ D.f * ((r : ℝ) ^ 2 * width D) ^ totalDegree D ≤ exp (D.f * D.a * D.logB ^ 3)

include hl in
/-- Existence of a denominator does not bound every valid denominator.
    Multiples can be arbitrarily bad in this estimate. -/
theorem loose_denominator :
    ∃ r : ℕ, 0 < r ∧ Uniform D r ∧ ¬ allowance D r := by
  let _ := Quadratic.fields cutoff
  obtain ⟨n, hn, clear⟩ := Grid.uniform D hl
  obtain ⟨k, hk⟩ := exists_nat_gt (exp (D.f * D.a * D.logB ^ 3))
  have kpos : 0 < k := by exact_mod_cast ((exp_pos _).trans hk)
  have pos := Nat.mul_pos kpos hn
  refine ⟨k * n, pos, ?_, ?_⟩
  · intro X
    obtain ⟨g, h⟩ := clear X
    refine ⟨g, ?_⟩
    intro i j
    change embed D (↑(k * n) : E D) * (g.val * X).val i j ∈ integers (E D)
    rw [Nat.cast_mul, map_mul, mul_assoc]
    apply (integers (E D)).mul_mem _ (h i j)
    rw [map_natCast]
    exact natCast_mem _ k
  · have degree : 0 < totalDegree D := by
      rw [totalDegree, card_active, towerDeg_eq]
      have := order_pos D
      unfold l₀
      positivity
    have ge : 1 ≤ ((k * n : ℕ) : ℝ) := by exact_mod_cast pos
    have width_ge : 1 ≤ (width D : ℝ) := by exact_mod_cast (width_gt_one D hl).le
    have base : ((k * n : ℕ) : ℝ) ≤ (((k * n : ℕ) : ℝ) ^ 2 * width D) :=
      (le_self_pow₀ ge (by decide : 2 ≠ 0)).trans (le_mul_of_one_le_right (sq_nonneg _) width_ge)
    have le := base.trans (le_self_pow₀ (ge.trans base) degree.ne')
    have bad := hk.trans_le (show (k : ℝ) ≤ ((k * n : ℕ) : ℝ) by
      exact_mod_cast Nat.le_mul_of_pos_right k hn)
    exact not_le_of_gt ((bad.trans_le le).trans_le
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))))

end Inequality.Ramification.Symmetric
end
