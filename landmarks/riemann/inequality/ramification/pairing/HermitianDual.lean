import PairingTest

noncomputable section
namespace Inequality.Ramification.Pairing
open New NumberField Quadratic.Level Quadratic.Level.Finite Quadratic.Level.Adjoint
open Definite Denominators Matrix Minimum
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

/-- The moved lattice is its own Hermitian dual over the ring of integers.
    The forward direction tests against approximations of individual columns. -/
theorem self_dual (X : Ambient D) (y : Minimum.Vector D) :
    (∀ v, Inside D X v → ∃ a : O D, Star.star v ⬝ᵥ y = a.val) ↔ Inside D X y := by
  constructor
  · intro test
    let I := Fin (width D)
    let family : (I × I) ⊕ I → A D :=
      Sum.elim (fun ij => X.val ij.1 ij.2) (fun i => embed D (y i))
    obtain ⟨r, hr, clears⟩ := clear_family (E D) family
    have hX : Clears (r : O D) X.val := fun i j => clears (.inl (i,j))
    intro j
    obtain ⟨v, u, hu, near⟩ := near_column D hr hX j
    exact test_entry D y (fun i => clears (.inr i)) hu near
      ((diagonal_iff (E D) _).mpr (test v (near_inside D hX hu near)))
  · intro hy v hv
    let M := (X⁻¹).val
    let a := embed D ∘ v
    let b := embed D ∘ y
    have inv : Mᴴ * M = 1 := (X⁻¹).property.1
    have eq : Star.star (M *ᵥ a) ⬝ᵥ (M *ᵥ b) = embed D (Star.star v ⬝ᵥ y) := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, inv, one_mulVec]
      simp [dotProduct, map_sum, star_embed, a, b]
    apply (diagonal_iff (E D) _).mp
    change embed D _ ∈ _
    rw [← eq]
    exact (integers (E D)).sum_mem fun i _ =>
      (integers (E D)).mul_mem (star_integral (E D) (hv i)) (hy i)

end Inequality.Ramification.Pairing
end
