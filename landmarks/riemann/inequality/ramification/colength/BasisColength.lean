import FamilyExtension
import FromIntegralFrames

noncomputable section
namespace Inequality.Divisibility.Colength
open Matrix Finset Adic Module

variable {s : ℕ} (v : Adic.Place) (L : AddSubgroup (Vec s))
    [Module.Finite ℤ L] [Module.Free ℤ L]

theorem pivots (k : ℕ) (a : Fin (k + 1) → integers v) :
    ∃ p, ∀ i, a p ∣ a i := by
  obtain ⟨p, _, h⟩ := exists_max_image univ (fun i => value v (a i)) univ_nonempty
  exact ⟨p, fun i => (divides_iff v _ _).mpr (h i (mem_univ _))⟩

def columns : Fin (finrank ℤ L) → Vec s := fun j => (finBasis ℤ L j).val

/-- A single matrix on a fixed integral basis suffices for every finite
    family, with no change in the determinant budget. -/
theorem for_basis (N : Submodule (integers v) (Vec s)) (z : integers v) :
    Carries N z (columns L) ↔
      ∀ n (x : Fin n → Vec s), (∀ i, x i ∈ L) → Carries N z x := by
  constructor
  · intro h n x hx
    let y : Fin n → L := fun i => ⟨x i, hx i⟩
    let b := finBasis ℤ L
    let C : Matrix (Fin n) (Fin (finrank ℤ L)) (integers v) :=
      Matrix.of fun i j => (b.repr (y i) j : ℤ)
    apply extend (pivots v) h x C
    intro i
    have eq := congrArg L.subtype (b.sum_repr (y i))
    rw [map_sum] at eq
    simp only [C, of_apply, Int.cast_smul_eq_zsmul]
    simp only [map_zsmul] at eq
    exact eq.symm
  · exact fun h => h _ _ fun i => (finBasis ℤ L i).property

end Inequality.Divisibility.Colength
end
