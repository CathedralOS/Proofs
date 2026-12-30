import ProbeColumns
import ReceiveBudget

noncomputable section
namespace Inequality.Divisibility.Minors
open Matrix Finset Adic

variable {n : ℕ} {I : Type} (v : Adic.Place)

theorem of_inverse {z : integers v} {x : I → Vec n}
    (B : Matrix (Fin n) (Fin n) ℂ) (paid : value v z ≤ value v B.det)
    (good : ∀ p : (Fin n ⊕ I) × Fin n, value v ((B *ᵥ augment x p.1) p.2) ≤ 1) :
    Fits v z 1 x := by
  have entries (i j : Fin n) : B i j ∈ integers v := by
    have h := good (.inl j, i)
    simp only [coordinate] at h
    exact h
  let A : Matrix (Fin n) (Fin n) (integers v) := Matrix.of fun i j => ⟨B i j, entries i j⟩
  have e : lift v A = B := rfl
  refine ⟨A, (divides_iff v _ _).mpr ?_, fun a i => ?_⟩
  · rw [← lift_det, e]
    exact paid
  · exact good (.inr a, i)

/-- Maximize over the augmented columns. Cramer's rule identifies
    every entry of every transformed column with a determinant ratio. -/
theorem of_unit_bound [Finite I] {z : integers v} {x : I → Vec n}
    (h : Bound v z 1 x) : Fits v z 1 x := by
  classical
  let J := Fin n ⊕ I
  let y := augment x
  let _ := Fintype.ofFinite I
  let e : Fin n → J := Sum.inl
  obtain ⟨s, _, best⟩ := exists_max_image univ (fun s => value v (select y s).det)
    ⟨e, mem_univ _⟩
  let M := select y s
  have large : 1 ≤ value v M.det := by
    simpa only [e, y, select_identity, det_one, map_one] using best e (mem_univ _)
  have unit : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr fun hz => by rw [hz, map_zero] at large; exact one_pos.not_ge large
  refine Transported.maximal_inverse ℝ (J × Fin n) (Fits v z 1 x) (· * ·) 1 (· ≤ ·)
    (fun _ _ _ => le_trans) (fun _ _ _ hd hxy => le_of_mul_le_mul_left hxy (one_pos.trans_le hd))
    (fun _ => (mul_one _).symm.le)
    (value v M.det) (value v z) (value v M⁻¹.det)
    (fun p => value v ((M⁻¹ *ᵥ y p.1) p.2))
    (fun p => value v (M.updateCol p.2 (y p.1)).det)
    large ?_ ?_ ?_ ?_ (of_inverse v M⁻¹)
  · have ones : ∀ j, weight 1 (s j) = 1 := by
      intro j
      cases s j <;> rfl
    rw [mul_comm, ← map_mul]
    exact (h s).trans_eq (prod_eq_one fun j _ => ones j)
  · rw [mul_comm, ← map_mul, det_nonsing_inv_mul_det _ unit, map_one]
  · rintro ⟨a, i⟩
    have eq := congrFun (M.det_smul_inv_mulVec_eq_cramer (y a) unit) i
    rw [Pi.smul_apply, smul_eq_mul, cramer_apply] at eq
    exact le_of_eq ((map_mul (value v) _ _).symm.trans (congrArg (value v) eq))
  · rintro ⟨a, i⟩
    change value v ((select y s).updateCol i (y a)).det ≤ _
    rw [replace]
    exact best _ (mem_univ _)

end Inequality.Divisibility.Minors
end
