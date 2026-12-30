import RowSelection

noncomputable section
namespace Inequality.Divisibility.Minors
open Adic Matrix Finset

variable {t n : ℕ} {I G : Type} (v : Adic.Place) (φ : I → Vec t →ₗ[ℂ] ℂ)

def samples (Y : G → Fin n → Vec t) (p : G × I) : Vec n :=
  fun j => φ p.2 (Y p.1 j)

/-- The same single matrix works for every probe, including those omitted
    from the selection. There is no loss in the real bound or exponent. -/
theorem all_rows {s : Fin t → I} (h : Dominates v φ s) (Y : G → Fin n → Vec t)
    (A : Matrix (Fin n) (Fin n) (integers v)) {b : ℝ} (pos : 0 ≤ b) :
    (∀ p i, value v ((lift v A *ᵥ samples φ Y p) i) ≤ b) ↔
    ∀ p i, value v ((lift v A *ᵥ samples (φ ∘ s) Y p) i) ≤ b := by
  refine ⟨fun h p i => h (p.1, s p.2) i, fun ha p i => ?_⟩
  let y := ∑ j, (A i j : ℂ) • Y p.1 j
  have eq (f : Vec t →ₗ[ℂ] ℂ) :
      f y = (lift v A *ᵥ (fun j => f (Y p.1 j))) i := by
    simp only [y, map_sum, map_smul, smul_eq_mul]
    rfl
  change value v ((lift v A *ᵥ (fun j => φ p.2 (Y p.1 j))) i) ≤ b
  rw [← eq]
  apply (compress v φ h y pos).mpr _ p.2
  intro j
  rw [eq]
  exact ha (p.1, j) i

theorem infinite_criterion [Finite G] {z : integers v} {b : ℝ}
    (sep : ∀ x, (∀ i, φ i x = 0) → x = 0) (disc : Levels v φ)
    (Y : G → Fin n → Vec t) (pos : 0 < b) :
    Fits v z b (samples φ Y) ↔ Bound v z b (samples φ Y) := by
  refine ⟨necessary v pos.le, fun h => ?_⟩
  obtain ⟨s, hs⟩ := exists_basis v φ (nonsingular φ sep) disc
  have selected : Bound v z b (samples (φ ∘ s) Y) :=
    restrict_bound v h (fun p : G × Fin t => (p.1, s p.2))
  obtain ⟨A, cost, good⟩ := (criterion v pos).mpr selected
  exact ⟨A, cost, (all_rows v φ hs Y A pos.le).mpr good⟩

end Inequality.Divisibility.Minors
end
