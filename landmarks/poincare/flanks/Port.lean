import Exterior

namespace Poincare.Flanks
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Set
open ConnectedSumQuotient
open scoped Manifold ContDiff
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool)

-- An extra local condition on the actual capping. The parameter on
-- the closed annulus is the height from Cylinder.level. Neither the
-- stage nor its quotient appears in the condition.
def CompatibleAt (w : Neck.S2) : Prop :=
  ∃ k : PartialDiffeomorph (𝓡 3) (𝓡 3) E.capped.Carrier M.Carrier ∞,
    E.capping.coreInclusion (E.tubes.coreBoundarySphere (a, s) w) ∈ k.source ∧
    (∀ p, E.capping.coreInclusion p ∈ k.source → k (E.capping.coreInclusion p) = p.val) ∧
    (∀ z, E.capping.cap (a, s) (ray z) ∈ k.source →
      k (E.capping.cap (a, s) (ray z)) = band E a (half E a s z))

def Compatible : Prop := ∀ w, CompatibleAt E a s w

variable {y : State E} [ChartedSpace Model (stage E y)]
    {A : Set (Ambient E)} {c : BallChart 3 (𝓡 3) (stage E y)}

theorem outer_point (m : Marked E a s y A c) (w : Neck.S2) :
    ∃ p : c.interior, p.val.val = port E a s w ∧ p.val.val ∈ A := by
  have both := (Set.ext_iff.mp m.seam _).mpr (mem_range_self w)
  obtain ⟨u, hu⟩ := (Set.ext_iff.mp m.punctured _).mpr (Or.inl both.2)
  change u.val.val = port E a s w at hu
  have inside : u.val ∈ c.interior := by
    refine enter E a s m _ (Or.inl (hu.symm ▸ both.2)) ?_
    intro b bad
    let v := (E.capping.attaching (a, s)).symm w
    have vhit : annulus E a s (v, Interiors.outer) = port E a s w :=
      (m.outer_eq v).trans (congrArg (port E a s) (Diffeomorph.apply_symm_apply _ _))
    have h := m.embedded.injective (bad.symm.trans (hu.trans vhit.symm))
    have wrong := congrArg (fun z : Shell => z.2.val) h
    norm_num [Interiors.inner, Interiors.outer] at wrong
  exact ⟨⟨_, inside⟩, hu, hu.symm ▸ both.2⟩

end Poincare.Flanks
