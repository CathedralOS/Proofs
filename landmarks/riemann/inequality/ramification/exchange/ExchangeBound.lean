import ReceiveExchange
import ScaledDet
import PivotChoice
import BoundCertificate

noncomputable section
namespace Inequality.Divisibility.Minors
open Matrix Finset Adic

variable {n : ℕ} {I J : Type} {v : Adic.Place}
    {y : J → Vec n} {w : J → ℝ} {s : Fin n → J}

theorem Pivot.maximum (h : Pivot v y w s) (hw : ∀ j, 0 < w j) (t : Fin n → J) :
    value v (select y t).det * (∏ j, w (s j)) ≤ value v (select y s).det * ∏ j, w (t j) := by
  let M := select y s
  have pos : 0 < value v M.det := h.positive
  have unit : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr fun hz => by rw [hz, map_zero] at pos; exact pos.false
  let B := M⁻¹ * select y t
  have fact : select y t = M * B := by
    unfold B
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ unit, one_mul]
  have entry (i j) : value v (B i j) * w (s i) ≤ w (t j) := by
    refine Transported.exchange_entry ℝ (· * ·) (· ≤ ·) (fun _ _ _ => le_trans)
      (fun a b c => (mul_assoc a b c).symm.le)
      _ _ _ _ _ (fun _ _ hxy => le_of_mul_le_mul_left hxy pos)
      (fun _ _ hxy => mul_le_mul_of_nonneg_right hxy (hw _).le) ?_ (h.exchange i (t j))
    have eq := congrFun (M.det_smul_inv_mulVec_eq_cramer (y (t j)) unit) i
    rw [Pi.smul_apply, smul_eq_mul, cramer_apply] at eq
    change value v M.det * value v ((M⁻¹ *ᵥ y (t j)) i) ≤ _
    exact le_of_eq ((map_mul (value v) _ _).symm.trans (congrArg (value v) eq))
  rw [fact, det_mul, map_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (scaled_det v B _ _ (fun _ => hw _) (fun _ => hw _) entry)
    (nonneg v _)

theorem Pivot.paid (h : Pivot v y w s) (hw : ∀ j, 0 < w j) {z : ℂ}
    (budget : value v (z * (select y s).det) ≤ ∏ j, w (s j)) (t : Fin n → J) :
    value v (z * (select y t).det) ≤ ∏ j, w (t j) := by
  have pos (u : Fin n → J) : 0 < ∏ j, w (u j) := prod_pos fun _ _ => hw _
  rw [map_mul] at budget ⊢
  exact Transported.exchange_budget ℝ (· * ·) (· ≤ ·) (fun _ _ _ => le_trans)
    _ _ _ _ _ (fun _ _ hxy => mul_le_mul_of_nonneg_left hxy (nonneg v _))
    (fun _ _ hxy => mul_le_mul_of_nonneg_right hxy (pos t).le)
    (fun _ _ hxy => le_of_mul_le_mul_right hxy (pos s))
    (mul_assoc _ _ _).le (mul_assoc _ _ _).symm.le (mul_comm _ _).le budget (h.maximum hw t)

def CheckedPivot (v : Adic.Place) (z : integers v) (cap : ℝ) (x : I → Vec n) : Prop :=
  ∃ s, Pivot v (augment x) (weight cap) s ∧
    value v ((z : ℂ) * (select (augment x) s).det) ≤ ∏ j, weight cap (s j)

theorem exchange_iff [Finite I] {z : integers v} {cap : ℝ} {x : I → Vec n}
    (hp : 0 < cap) : CheckedPivot v z cap x ↔ Bound v z cap x := by
  have hw (a : Fin n ⊕ I) : 0 < weight cap a := by
    cases a <;> first | exact one_pos | exact hp
  constructor
  · rintro ⟨s, pivot, budget⟩
    exact pivot.paid hw budget
  · intro bound
    obtain ⟨s, pivot⟩ := pivot_exists v (augment x) (weight cap) hw Sum.inl
      (by rw [select_identity, det_one, map_one]; exact one_pos)
    exact ⟨s, pivot, bound s⟩

end Inequality.Divisibility.Minors
end
