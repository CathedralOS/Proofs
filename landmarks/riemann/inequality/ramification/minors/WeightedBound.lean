import ProbeRadius
import MaximalMinor
import MinorCost

noncomputable section
namespace Inequality.Divisibility.Minors
open Matrix Finset Adic

variable {n : ℕ} {I : Type} (v : Adic.Place)

private theorem normalized {z : integers v} {x : I → Vec n} {a : ℂ}
    (ha : 0 < value v a) (h : Bound v z (value v a) x) :
    Bound v z 1 (fun i => a⁻¹ • x i) := by
  intro s
  let w : Fin n ⊕ I → ℂ := Sum.elim (fun _ => 1) (fun _ => a)
  have norm (j : Fin n ⊕ I) : value v (w j) = weight (value v a) j := by
    cases j with
    | inl => exact map_one _
    | inr => rfl
  have scalar (j : Fin n ⊕ I) :
      augment (fun i => a⁻¹ • x i) j = (w j)⁻¹ • augment x j := by
    cases j with
    | inl i =>
      change _ = (1 : ℂ)⁻¹ • _
      rw [inv_one, one_smul]
      rfl
    | inr => rfl
  have eq : select (augment (fun i => a⁻¹ • x i)) s =
      Matrix.of (fun i j => (w (s j))⁻¹ * select (augment x) s i j) := by
    ext i j
    simp only [select, of_apply, scalar, Pi.smul_apply, smul_eq_mul]
  have positive : 0 < ∏ j, value v (w (s j)) := by
    apply prod_pos
    intro j _
    rw [norm]
    cases s j <;> first | exact one_pos | exact ha
  have ones (j : Fin n) : weight 1 (s j) = 1 := by cases s j <;> rfl
  rw [eq, det_mul_row, prod_inv_distrib, mul_left_comm, map_mul, map_inv₀, map_prod,
    inv_mul_le_iff₀ positive, prod_eq_one (fun j _ => ones j), mul_one]
  simpa only [norm] using h s

/-- Exact criterion, with the original real threshold. No rounding of
    the local gain or the determinant budget occurs. -/
theorem criterion [Finite I] {z : integers v} {b : ℝ} {x : I → Vec n} (hb : 0 < b) :
    Fits v z b x ↔ Bound v z b x := by
  refine ⟨necessary v hb.le, fun h => ?_⟩
  obtain ⟨a, pos, small, ha⟩ := attainable v hb h
  obtain ⟨A, cost, good⟩ := of_unit_bound v (normalized v pos ha)
  refine ⟨A, cost, fun p i => ?_⟩
  have hrow := good p i
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    inv_mul_le_iff₀ pos, mul_one] at hrow
  exact hrow.trans small

end Inequality.Divisibility.Minors
end
