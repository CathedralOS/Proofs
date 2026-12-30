import Marked

namespace Poincare.Interiors
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Poincare.Embedding Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

-- Each cap has its own original angular parametrization. Identify
-- the two unit boundaries precisely when their port directions agree.
noncomputable def turn (a : E.tubes.Index) (s : Bool) : Neck.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Neck.S2 :=
  (E.capping.attaching (a, s)).trans (E.capping.attaching (a, !s)).symm

theorem same_direction (a : E.tubes.Index) (s : Bool) (p q : Neck.S2) :
    turn E a s p = q ↔ E.capping.attaching (a, s) p = E.capping.attaching (a, !s) q := by
  constructor
  · intro h
    rw [← h]
    exact (Diffeomorph.apply_symm_apply _ _).symm
  intro h
  apply (E.capping.attaching (a, !s)).injective
  exact (Diffeomorph.apply_symm_apply _ _).trans h

theorem match_boundary {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace Model X] [ChartedSpace Model Y]
    (a : E.tubes.Index) (s : Bool) (c : BallChart 3 (𝓡 3) X) (d : BallChart 3 (𝓡 3) Y)
    (p q : Neck.S2) :
    ConnectedSumQuotient.inl c d (turn E a s).toHomeomorph (c.boundaryMap p) =
      ConnectedSumQuotient.inr c d (turn E a s).toHomeomorph (d.boundaryMap q) ↔
    E.capping.attaching (a, s) p = E.capping.attaching (a, !s) q := by
  rw [← same_direction E a s p q, ConnectedSumQuotient.boundary_eq]
  exact (ConnectedSumQuotient.inr_injective c d (turn E a s).toHomeomorph).eq_iff.trans
    d.boundaryMap_injective.eq_iff

end Poincare.Interiors
