import Quotient
import Overlap

namespace Poincare.Cylinder
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

open ConnectedSumQuotient

variable (x : State E) (e : End E)
    [ChartedSpace Model (stage E (single E (node E e)))]
    [ChartedSpace Model (stage E (drop E x e))]
    (c : BallChart 3 (𝓡 3) (stage E (single E (node E e))))
    (d : BallChart 3 (𝓡 3) (stage E (drop E x e)))

def Realizes (H : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₜ stage E x) :
    Prop :=
  ∃ (f : Piece E e.1 e.2 (tip E x e) c) (g : Piece E e.1 (!e.2) (rest E x e) d),
    (∀ p, (H (inl c d (Interiors.turn E e.1 e.2).toHomeomorph p)).val = f.map p) ∧
    (∀ q, (H (inr c d (Interiors.turn E e.1 e.2).toHomeomorph q)).val = g.map q)

theorem assemble (cut : Surgery E x e)
    (left : Marked E e.1 e.2 (single E (node E e)) (tip E x e) c)
    (right : Marked E e.1 (!e.2) (drop E x e) (rest E x e) d) :
    ∃ H : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₜ stage E x,
      Realizes E x e c d H := by
  let : CompactSpace (stage E (single E (node E e))) :=
    isCompact_iff_compactSpace.mp (space_compact E _ _)
  let : CompactSpace (stage E (drop E x e)) :=
    isCompact_iff_compactSpace.mp (space_compact E _ _)
  obtain ⟨f⟩ := piece E _ _ left cut.tip_compact cut.near
  obtain ⟨g⟩ := piece E _ _ right cut.rest_compact cut.far
  have cover : range f.map ∪ range g.map = stage E x := by
    rw [f.image, g.image, cut.source, ← full E e.1 e.2]
    ac_rfl
  obtain ⟨H, l, r⟩ := sew c d (Interiors.turn E e.1 e.2).toHomeomorph f.map g.map f.inj g.inj
    (cross E _ _ left right f g cut.disjoint cut.near cut.far) _ cover
  exact ⟨H, f, g, l, r⟩

/-- info: 'Poincare.Cylinder.assemble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms assemble

end Poincare.Cylinder
