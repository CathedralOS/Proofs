import RowCorrection
import ReceiveSweep

noncomputable section
namespace Inequality.Divisibility.Minors
open Adic Finset Matrix

variable {n : ℕ} {J : Type} {v : Adic.Place} {y : J → Vec n} {w : J → ℝ}
    {s : Fin n → J} {i j : Fin n}
local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

def Settled (v : Adic.Place) (y : J → Vec n) (w : J → ℝ) (s : Fin n → J) (i : Fin n) : Prop :=
  ∀ a, value v (((select y s)⁻¹ *ᵥ y a) i) * w (s i) ≤ w a

private theorem unit_of_pos {M : Matrix (Fin n) (Fin n) ℂ}
    (pos : 0 < value v M.det) : IsUnit M.det :=
  isUnit_iff_ne_zero.mpr fun hz => by rw [hz, map_zero] at pos; exact pos.false

theorem settled_iff (pos : 0 < value v (select y s).det) :
    Settled v y w s i ↔ ∀ a,
      value v ((select y s).updateCol i (y a)).det * w (s i) ≤ value v (select y s).det * w a := by
  apply forall_congr'
  intro a
  have eq := congrFun ((select y s).det_smul_inv_mulVec_eq_cramer (y a) (unit_of_pos pos)) i
  rw [Pi.smul_apply, smul_eq_mul, cramer_apply] at eq
  rw [← eq, map_mul, mul_assoc, mul_le_mul_iff_right₀ pos]

private theorem subtract_bound (v : Adic.Place) (x p a : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (limit : ℝ) (first : value v x * r ≤ limit)
    (second : value v p * value v a * r ≤ limit) : value v (x - p * a) * r ≤ limit := by
  rw [← map_mul] at second
  change ‖v.iso (_ - _)‖ * r ≤ _
  rw [map_sub, sub_eq_add_neg]
  refine (mul_le_mul_of_nonneg_right (PadicAlgCl.isNonarchimedean v.below _ _) hr).trans ?_
  rw [norm_neg, max_mul_of_nonneg _ _ hr]
  exact max_le first second

/-- Once settled, a row survives any other column replacement which
    settles its own row. The updated entry need not be smaller. -/
theorem Settled.preserve (old : Settled v y w s j) (hw : ∀ a, 0 < w a)
    (pos : 0 < value v (select y s).det) (ne : j ≠ i) (a : J)
    (next : 0 < value v (select y (Function.update s i a)).det)
    (chosen : Settled v y w (Function.update s i a) i) :
    Settled v y w (Function.update s i a) j := by
  intro b
  have picked := chosen b
  rw [Function.update_self, ← replace] at picked
  rw [← replace] at next
  rw [Function.update_of_ne ne, ← replace, correction _ i j ne _ _ (unit_of_pos pos) (unit_of_pos next)]
  exact Transported.preserve_entry ℝ (· * ·) (· ≤ ·) (fun _ _ _ => le_trans)
    (fun x p q => (mul_assoc x p q).le) _ _ _ _ _ _ _
    (fun _ _ h => mul_le_mul_of_nonneg_left h (nonneg v _))
    (subtract_bound v _ _ _ _ (hw _).le) (old b) (old a) picked

end Inequality.Divisibility.Minors
end
