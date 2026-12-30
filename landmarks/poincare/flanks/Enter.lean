import Cap

namespace Poincare.Flanks
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Set
open ConnectedSumQuotient
open scoped Manifold ContDiff
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool)
    {y : State E} [ChartedSpace Model (stage E y)]
    {A : Set (Ambient E)} {c : BallChart 3 (𝓡 3) (stage E y)}

theorem enter (m : Marked E a s y A c) (p : stage E y)
    (inPart : p.val ∈ A ∪ range (annulus E a s))
    (miss : ∀ z, p.val ≠ annulus E a s (z, Interiors.inner)) :
    p ∈ c.interior := by
  obtain ⟨w, hw⟩ := (Set.ext_iff.mp m.punctured _).mpr inPart
  change w.val.val = p.val at hw
  have eq : w.val = p := Subtype.ext hw
  rcases c.interior_boundary_cover w with ⟨v, rfl⟩ | ⟨z, rfl⟩
  · exact eq ▸ v.property
  exact (miss z (hw.symm.trans (m.inner_eq z))).elim

theorem enter_ring (m : Marked E a s y A c) (p : stage E y) (u : ringDomain)
    (h : p.val = annulus E a s (polar u)) : p ∈ c.interior := by
  refine enter E a s m p (Or.inr ⟨polar u, h.symm⟩) ?_
  intro z bad
  have eq := congrArg (fun v : Shell => v.2.val) (m.embedded.injective (h.symm.trans bad))
  exact (bounds u).1.ne' eq

theorem enter_open (m : Marked E a s y A c)
    (space : stage E y = A ∪ range (ball E a s)) (u : uncap E y a s) :
    u.val ∈ c.interior := by
  have miss : u.val.val ∉ range (ball E a s) := u.property
  have mem := (Set.ext_iff.mp space _).mp u.val.property
  refine enter E a s m u.val (Or.inl (mem.resolve_right miss)) ?_
  exact fun z bad => miss ⟨ray (z, Interiors.inner), bad.symm⟩

end Poincare.Flanks
