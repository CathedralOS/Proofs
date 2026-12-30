import ProbeColumns
import ReceiveSpan

noncomputable section
namespace Inequality.Divisibility.Minors
open Matrix Adic Finset

variable {t : ℕ} {I : Type} (v : Adic.Place) (φ : I → Vec t →ₗ[ℂ] ℂ)

/-- Columns of the coordinate matrix of a family of linear functionals. -/
def rows (i : I) : Vec t := fun j => φ i (Pi.single j 1)

private theorem recover (i : I) (x : Vec t) : x ⬝ᵥ rows φ i = φ i x := by
  have eq : ∑ j, x j • (Pi.single j (1 : ℂ) : Vec t) = x := by
    ext k
    simp [Pi.single_apply]
  calc
    _ = φ i (∑ j, x j • (Pi.single j (1 : ℂ) : Vec t)) := by
      simp only [dotProduct, rows, map_sum, map_smul, smul_eq_mul]
    _ = _ := congrArg _ eq

/-- A separating family has full rank. In particular the determinant
    argument needs no independent choice of an initial basis. -/
theorem nonsingular (sep : ∀ x, (∀ i, φ i x = 0) → x = 0) :
    ∃ s, IsUnit (select (rows φ) s).det := by
  classical
  have full : Submodule.span ℂ (Set.range (rows φ)) = ⊤ := by
    rw [← Submodule.dualAnnihilator_eq_bot_iff]
    apply eq_bot_iff.mpr
    intro f hf
    let y := rows (fun _ : Unit => f) ()
    have vanishes : y = 0 := by
      apply sep
      intro i
      rw [← recover, dotProduct_comm, show rows φ i ⬝ᵥ y = f (rows φ i) from
        recover (fun _ : Unit => f) () _]
      exact (Submodule.mem_dualAnnihilator f).mp hf _ (Submodule.subset_span ⟨i, rfl⟩)
    change f = 0
    apply LinearMap.ext
    intro x
    change f x = 0
    rw [← show x ⬝ᵥ y = f x from recover (fun _ : Unit => f) () x, vanishes, dotProduct_zero]
  obtain ⟨S, subset, span, indep⟩ := exists_linearIndependent ℂ (Set.range (rows φ))
  have top : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : S → Vec t)) := by
    rw [Subtype.range_coe, span, full]
  let b : Module.Basis S ℂ (Vec t) := Module.Basis.mk indep top
  let _ := FiniteDimensional.fintypeBasisIndex b
  have card : Fintype.card S = t := by
    rw [← Module.finrank_eq_card_basis b]
    simp [Vec]
  let e := Fintype.equivFinOfCardEq card
  have members (j : Fin t) : ∃ i, rows φ i = b.reindex e j := by
    rw [Module.Basis.reindex_apply]
    unfold b
    rw [Module.Basis.mk_apply]
    exact subset (e.symm j).property
  choose s hs using members
  refine ⟨s, (isUnit_iff_isUnit_det _).mp (linearIndependent_col_iff_isUnit.mp ?_)⟩
  have eq : (select (rows φ) s).col = b.reindex e := funext hs
  rw [eq]
  exact (b.reindex e).linearIndependent

/-- A basis whose determinant cannot be improved by a single exchange.
    The other probes may be indexed by an infinite set. -/
structure Dominates (s : Fin t → I) : Prop where
  invertible : IsUnit (select (rows φ) s).det
  exchange : ∀ j i, value v (select (rows φ) (Function.update s j i)).det ≤
    value v (select (rows φ) s).det

theorem compress {s : Fin t → I} (h : Dominates v φ s) (x : Vec t) {b : ℝ} (hb : 0 ≤ b) :
    (∀ i, value v (φ i x) ≤ b) ↔ ∀ j, value v (φ (s j) x) ≤ b := by
  refine ⟨fun a j => a (s j), fun a i => ?_⟩
  let M := select (rows φ) s
  let c := M⁻¹ *ᵥ rows φ i
  have unit : IsUnit M.det := h.invertible
  have positive : 0 < value v M.det := norm_pos_iff.mpr
    ((map_ne_zero_iff v.iso v.iso.injective).mpr unit.ne_zero)
  have small (j : Fin t) : value v (c j) ≤ 1 := by
    have eq := congrFun (M.det_smul_inv_mulVec_eq_cramer (rows φ i) unit) j
    rw [Pi.smul_apply, smul_eq_mul, cramer_apply] at eq
    apply le_of_mul_le_mul_left _ positive
    rw [mul_one, ← map_mul, show M.det * c j = _ from eq]
    unfold M
    rw [replace]
    exact h.exchange j i
  have expand : rows φ i = ∑ j, c j • rows φ (s j) := by
    have eq : M *ᵥ c = rows φ i := by
      unfold c
      rw [mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
    rw [← eq]
    ext k
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun j _ => mul_comm (M k j) (c j)
  let eval : Unit → Vec t →ₗ[ℂ] ℂ := fun _ => dotProductBilin ℂ ℂ x
  let N := Colength.bounded v eval b hb
  have mem : rows φ i ∈ N := by
    refine Transported.row_span ℂ (Vec t) (Fin t) (· • ·) (fun f => ∑ j, f j)
      Eq (· ∈ N) (fun z => value v z ≤ 1) (fun _ _ e h => e.symm ▸ h)
      (fun d _ hd hx => N.smul_mem (⟨d, hd⟩ : integers v) hx)
      (fun _ h => N.sum_mem (fun j _ => h j))
      (rows φ i) (fun j => rows φ (s j)) c (fun j => c j • rows φ (s j))
      expand (fun _ => rfl) small ?_
    intro j _
    change value v (x ⬝ᵥ rows φ (s j)) ≤ b
    rw [recover]
    exact a j
  rw [← recover]
  exact mem ()

end Inequality.Divisibility.Minors
end
