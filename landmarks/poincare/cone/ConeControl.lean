import ConeShell

namespace Poincare.Cone
open Metric
noncomputable section

private def axis (i : Fin 3) : Surface Space := ⟨EuclideanSpace.single i 1, by simp⟩

/-- The forward map cannot replace the inverse in boundary correction.
    The three coordinate axes give a concrete counterexample on S². -/
theorem wrong_direction :
    ∃ (b : Surface Space ≃ₜ Surface Space) (z : Surface Space),
      extend b.symm (b z : Space) = (z : Space) ∧ extend b (b z : Space) ≠ (z : Space) := by
  let σ : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  let b : Surface Space ≃ₜ Surface Space :=
    L.toContinuousLinearEquiv.toHomeomorph.subtype (fun x => by
      change x ∈ sphere (0 : Space) 1 ↔ L x ∈ sphere (0 : Space) 1
      rw [mem_sphere, mem_sphere, dist_zero_right, dist_zero_right, L.norm_map])
  have turn (i : Fin 3) : b (axis i) = axis (σ i) :=
    Subtype.ext (EuclideanSpace.piLpCongrLeft_single σ i (1 : ℝ))
  refine ⟨b, axis 0, ?_, ?_⟩
  · simpa using ray b.symm (b (axis 0)) 1 zero_le_one
  have forward : extend b (b (axis 0) : Space) = (b (b (axis 0)) : Space) := by
    simpa using ray b (b (axis 0)) 1 zero_le_one
  rw [forward, turn, turn, show σ (σ 0) = 1 by unfold σ; decide]
  intro e
  have value := congrArg (fun x : Space => x 0) e
  simp [axis] at value

/-- info: 'Poincare.Cone.wrong_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrong_direction

end
end Poincare.Cone
