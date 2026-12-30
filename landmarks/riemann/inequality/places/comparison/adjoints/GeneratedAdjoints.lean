import FalseLiftSplit
import ReceiveNormal

noncomputable section
namespace Inequality.Adic.Comparison
open Module
variable {n : ℕ} {c : Coordinates n} {σ : ℂ ≃+* ℂ} {S H : End ℂ (Vec n)}

/-- A dual of S need only commute with the final operator H.
    The generators of H need not commute with one another. -/
def HasDual (c : Coordinates n) (σ : ℂ ≃+* ℂ) (H S : End ℂ (Vec n)) : Prop :=
  ∃ J : End ℂ (Vec n), Commute H J ∧ ∀ x y,
    inner ℂ (c.arch σ (S x)) (c.arch σ y) = inner ℂ (c.arch σ x) (c.arch σ (J y))

namespace HasDual
theorem generated {G : Set (End ℂ (Vec n))}
    (basic : ∀ A ∈ G, HasDual c σ H A) (built : S ∈ Algebra.adjoin ℂ G) :
    HasDual c σ H S := by
  induction built using Algebra.adjoin_induction with
  | mem A h => exact basic A h
  | algebraMap a =>
    -- The coefficient depends on the embedding. Complex conjugation
    -- need not commute with an automorphism of the abstract field.
    let b := σ.symm (Star.star (σ a))
    refine ⟨algebraMap ℂ _ b, Algebra.commutes _ _ |>.symm, fun x y => ?_⟩
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      Coordinates.arch_smul, inner_smul_left, inner_smul_right, b, RingEquiv.apply_symm_apply]
    rfl
  | add A B _ _ hA hB =>
    obtain ⟨J, hJ, move⟩ := hA
    obtain ⟨K, hK, swap⟩ := hB
    refine ⟨J + K, hJ.add_right hK, fun x y => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, Coordinates.arch_add, Coordinates.arch_add,
      inner_add_left, inner_add_right, move, swap]
  | mul A B _ _ hA hB =>
    obtain ⟨J, hJ, move⟩ := hA
    obtain ⟨K, hK, swap⟩ := hB
    refine ⟨K * J, hK.mul_right hJ, fun x y => ?_⟩
    rw [mul_apply_eq_comp, mul_apply_eq_comp, move, swap]

theorem perpendicular (d : HasDual c σ H H) (x y : Vec n) (hy : H y = 0) :
    inner ℂ (c.arch σ (H x)) (c.arch σ y) = 0 := by
  obtain ⟨J, comm, move⟩ := d
  refine Transported.normal_range _ H J (· = 0)
    (fun a b => inner ℂ (c.arch σ a) (c.arch σ b) = 0) ?_ ?_ ?_ ?_ ?_ x y hy
  · intro a h
    rw [← mul_apply_eq_comp, comm.eq, mul_apply_eq_comp, h, map_zero]
  · intro a b h
    rw [h, Coordinates.arch_zero, inner_zero_left]
  · intro a b h
    rwa [← move]
  · intro a h
    exact c.arch_inj σ ((inner_self_eq_zero.mp h).trans (c.arch_zero σ).symm)
  · intro a b h
    rwa [move, inner_eq_zero_symm]

theorem projector (d : HasDual c σ H H) (idem : ∀ x, H (H x) = H x) (x y : Vec n) :
    inner ℂ (c.arch σ (H x)) (c.arch σ y) =
      inner ℂ (c.arch σ x) (c.arch σ (H y)) := by
  have subtract (z : Vec n) : c.arch σ (z - H z) = c.arch σ z - c.arch σ (H z) := by
    rw [eq_sub_iff_add_eq, ← Coordinates.arch_add, sub_add_cancel]
  have first := d.perpendicular x (y - H y) (by rw [map_sub, idem, sub_self])
  have second := inner_eq_zero_symm.mp (d.perpendicular y (x - H x) (by rw [map_sub, idem, sub_self]))
  rw [subtract, inner_sub_right] at first
  rw [subtract, inner_sub_left] at second
  exact (sub_eq_zero.mp first).trans (sub_eq_zero.mp second).symm

end HasDual
end Inequality.Adic.Comparison
end
