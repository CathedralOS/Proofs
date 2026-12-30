import RallisProduct
import Lean.Util.CollectAxioms

noncomputable section
namespace Inequality.Adic.Metrics.Traces
open Module Matrix Finset
open scoped Fin.NatCast

def shift (t : ℕ) [NeZero t] : Operator t :=
  LinearMap.pi fun i => LinearMap.proj (i + 1)

theorem shift_apply {t : ℕ} [NeZero t] (k : ℕ) (v : Vec t) (i : Fin t) :
    (shift t ^ k) v i = v (i + (k : Fin t)) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih]
    change v (i + (k : Fin t) + 1) = _
    rw [Nat.cast_succ, add_assoc]

theorem trace_shift {t : ℕ} [NeZero t] {k : ℕ} (hk : k ∈ Ico 1 t) :
    LinearMap.trace ℂ (Vec t) (shift t ^ k) = 0 := by
  have tr := Matrix.trace_toLin'_eq (LinearMap.toMatrix' (shift t ^ k))
  rw [toLin'_toMatrix', Matrix.trace] at tr
  refine tr.trans (sum_eq_zero fun i _ => ?_)
  rw [diag_apply, LinearMap.toMatrix'_apply, shift_apply]
  apply Pi.single_eq_of_ne
  intro eq
  have divides : t ∣ k := Fin.natCast_eq_zero.mp (add_eq_left.mp eq)
  exact (mem_Ico.mp hk).2.not_ge (Nat.le_of_dvd (mem_Ico.mp hk).1 divides)

/-- For every positive dimension, the first t−1 powers fail to distinguish
    two invertible operators with different determinants. -/
theorem sharp (t : ℕ) (ht : 0 < t) :
    ∃ A B : Operator t, A.det ≠ 0 ∧ B.det ≠ 0 ∧
      (∀ k ∈ Ico 1 t, LinearMap.trace ℂ (Vec t) (A ^ k) = LinearMap.trace ℂ (Vec t) (B ^ k)) ∧
      A.det ≠ B.det ∧ ¬ (∀ μ,
        finrank ℂ (A.maxGenEigenspace μ) = finrank ℂ (B.maxGenEigenspace μ)) := by
  let _ : NeZero t := ⟨ht.ne'⟩
  let U := shift t
  have cycle : U ^ t = 1 := by
    apply LinearMap.ext
    intro v
    funext i
    change (shift t ^ t) v i = v i
    rw [shift_apply, Fin.natCast_eq_zero.mpr (dvd_refl t), add_zero]
  have nz : U.det ≠ 0 := by
    intro e
    have h : U.det ^ t = 1 := by rw [← map_pow, cycle, map_one]
    rw [e, zero_pow ht.ne'] at h
    exact zero_ne_one h
  have factor : ((2 : ℂ) • U).det = (2 : ℂ) ^ t * U.det := by
    rw [LinearMap.det_smul]
    simp [Vec]
  have different : U.det ≠ ((2 : ℂ) • U).det := by
    rw [factor]
    have strict : (1 : ℕ) < 2 ^ t := one_lt_pow₀ (by decide) ht.ne'
    have ne : (1 : ℂ) ≠ 2 ^ t := by exact_mod_cast strict.ne
    exact fun h => ne (mul_right_cancel₀ nz ((one_mul U.det).trans h))
  refine ⟨U, (2 : ℂ) • U, nz, ?_, ?_, different, fun h => different (transfer h)⟩
  · rw [factor]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) nz
  · intro k hk
    rw [smul_pow, map_smul, show LinearMap.trace ℂ (Vec t) (U ^ k) = 0 from trace_shift hk,
      smul_zero]

open Lean
run_cmd do
  let axioms ← collectAxioms ``sharp
  unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
    throwError "Unexpected axioms for sharpness {axioms}"

end Inequality.Adic.Metrics.Traces
end
