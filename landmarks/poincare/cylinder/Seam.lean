import Stage
import Normalize
import Assembly

namespace Poincare.Cylinder
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

open ConnectedSumQuotient

-- With the two sign choices forced by the ports, both branches of
-- the quotient collar give the same affine coordinate through zero.
theorem left_level (s : Bool) (t : ℝ) (ht : 1 + t ∈ Icc (1 : ℝ) 2) :
    level s (scale _ ht) = signed s t := by
  cases s <;> simp [level, scale, signed] <;> ring

theorem right_level (s : Bool) (t : ℝ) (ht : 1 - t ∈ Icc (1 : ℝ) 2) :
    level (!s) (scale _ ht) = signed s t := by
  cases s <;> simp [level, scale, signed] <;> ring

variable (x : State E) (e : End E)
    [ChartedSpace Model (stage E (single E (node E e)))]
    [ChartedSpace Model (stage E (drop E x e))]
    (c : BallChart 3 (𝓡 3) (stage E (single E (node E e))))
    (d : BallChart 3 (𝓡 3) (stage E (drop E x e)))
    (H : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₜ stage E x)
    (left : Calibrated E e.1 e.2 (single E (node E e)) c)
    (right : Calibrated E e.1 (!e.2) (drop E x e) d)
    (model : Realizes E x e c d H)

include left right model

theorem formula (p : CollarDomain) :
    (H (collarMap c d (Interiors.turn E e.1 e.2) p)).val =
      strip E e.1 (axial E e.1 e.2 p) := by
  obtain ⟨f, g, l, r⟩ := model
  rcases le_or_gt 0 p.2.val with h | h
  · rw [collarMap_of_nonneg c d _ p h, l, f.radial _ _ (left _ _ _)]
    apply congrArg (strip E e.1)
    exact Subtype.ext (Prod.ext rfl (Subtype.ext (left_level e.2 p.2.val ⟨(collar_left_radius p.2 h).1,
      (collar_left_radius p.2 h).2.le.trans (by norm_num)⟩)))
  rw [collarMap_of_neg c d _ p h, r, g.radial _ _ (right _ _ _)]
  apply congrArg (strip E e.1)
  have eq := (same_direction E e.1 e.2 p.1 _).mp rfl
  exact Subtype.ext (Prod.ext eq.symm (Subtype.ext (right_level e.2 p.2.val ⟨(collar_right_radius p.2 h.le).1,
    (collar_right_radius p.2 h.le).2.le.trans (by norm_num)⟩)))

theorem regular (hx : Good E x) (leaf : Active E x e) :
    let _ := Patches.atlas E x hx
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
      (H ∘ collarMap c d (Interiors.turn E e.1 e.2)) :=
  local_stage E x hx e.1 e.2 leaf.mem _ (formula E x e c d H left right model)

/-- info: 'Poincare.Cylinder.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms regular

end Poincare.Cylinder
