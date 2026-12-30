import Bicollar

namespace Poincare.Radial
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (v : Speed)

def Paired (p : E.capped.Carrier) (q : M.Carrier) : Prop :=
  (∃ b : E.tubes.core, p = E.capping.coreInclusion b ∧ q = b.val) ∨
  ∃ z, p = E.capping.cap (a, s) (ray z) ∧
    q = band E a (half E a s (slide v z))

theorem touch (b : E.tubes.core) (z : Shell)
    (h : E.capping.coreInclusion b = E.capping.cap (a, s) (ray z)) :
    b.val = band E a (half E a s (slide v z)) := by
  obtain ⟨w, hw⟩ := (Set.ext_iff.mp (E.capping.core_cap_intersection (a, s)) _).mp
    ⟨mem_range_self b, _, h.symm⟩
  have eq := congrArg (dst E) h
  have p : port E a s w = annulus E a s z := (congrArg (dst E) hw).trans eq
  let y := (E.capping.attaching (a, s)).symm w
  have e : annulus E a s (y, Interiors.outer) = port E a s w :=
    (outside_end E a s y).trans (congrArg (port E a s) (Diffeomorph.apply_symm_apply _ _))
  have outer := (Interiors.collar E a s).injective (e.trans p)
  have same : slide v z = z := by rw [← outer, rim]
  apply (src_emb E).injective
  change src E b.val = side E a s (slide v z)
  rw [same, common, ← outer, at_outer]
  exact (congrArg (dst E) hw).symm.trans e.symm

theorem unique {p : E.capped.Carrier} {q r : M.Carrier}
    (u : Paired E a s v p q) (w : Paired E a s v p r) : q = r := by
  rcases u with ⟨b, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ <;>
    rcases w with ⟨c, h, rfl⟩ | ⟨y, h, rfl⟩
  · exact (src_emb E).injective ((common E b).trans ((congrArg (dst E) h).trans (common E c).symm))
  · exact touch E a s v b y h
  · exact (touch E a s v c z h.symm).symm
  have eq : z = y := (Interiors.collar E a s).injective (congrArg (dst E) h)
  rw [eq]

end Poincare.Radial
