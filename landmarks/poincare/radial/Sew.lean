import Piece

namespace Poincare.Radial
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

-- Two pairs of embeddings with the same images and unchanged boundary
-- values give the same cross-piece identifications.
theorem preserve {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace Model X] [ChartedSpace Model Y]
    (c : BallChart 3 (𝓡 3) X) (d : BallChart 3 (𝓡 3) Y) (t : Neck.S2 ≃ₜ Neck.S2)
    {f u : c.Punctured → W} {g v : d.Punctured → W}
    (hu : Function.Injective u) (hv : Function.Injective v)
    (le : ∀ z, u (c.boundaryMap z) = f (c.boundaryMap z))
    (re : ∀ z, v (d.boundaryMap z) = g (d.boundaryMap z))
    (lu : range u = range f) (rv : range v = range g)
    (old : ∀ p q, inl c d t p = inr c d t q ↔ f p = g q)
    (p q) : inl c d t p = inr c d t q ↔ u p = v q := by
  rw [inl_eq_inr_iff]
  constructor
  · rintro ⟨z, rfl, rfl⟩
    rw [le, re]
    exact (old _ _).mp (boundary_eq c d t z)
  intro h
  obtain ⟨p', hp⟩ := (Set.ext_iff.mp lu _).mp (mem_range_self p)
  obtain ⟨q', hq⟩ := (Set.ext_iff.mp rv _).mp (mem_range_self q)
  obtain ⟨z, rfl, rfl⟩ := (inl_eq_inr_iff c d t _ _).mp
    ((old p' q').mpr (hp.trans (h.trans hq.symm)))
  rw [← hu ((le _).trans hp), ← hv ((re _).trans hq)]
  exact ⟨z, rfl, rfl⟩

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (x : State E) (e : End E)
    [ChartedSpace Model (stage E (single E (node E e)))]
    [ChartedSpace Model (stage E (drop E x e))]
    (c : BallChart 3 (𝓡 3) (stage E (single E (node E e))))
    (d : BallChart 3 (𝓡 3) (stage E (drop E x e)))
    (H : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₜ stage E x)
variable (v w : Speed)

def Runs (G : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₜ stage E x) :
    Prop :=
  ∃ (l : Revised E e.1 e.2 v (tip E x e) c)
    (r : Revised E e.1 (!e.2) w (rest E x e) d),
    (∀ p, (G (inl c d (Interiors.turn E e.1 e.2).toHomeomorph p)).val = l.map p) ∧
    (∀ p, (G (inr c d (Interiors.turn E e.1 e.2).toHomeomorph p)).val = r.map p)

theorem sew_adjusted (cut : Surgery E x e)
    (left : Marked E e.1 e.2 (single E (node E e)) (tip E x e) c)
    (right : Marked E e.1 (!e.2) (drop E x e) (rest E x e) d)
    (model : Realizes E x e c d H) :
    ∃ G, Runs E x e c d v w G := by
  let : CompactSpace (stage E (single E (node E e))) :=
    isCompact_iff_compactSpace.mp (space_compact E _ _)
  let : CompactSpace (stage E (drop E x e)) :=
    isCompact_iff_compactSpace.mp (space_compact E _ _)
  obtain ⟨f, g, _, _⟩ := model
  obtain ⟨l⟩ := replace E _ _ v left cut.tip_compact cut.near
  obtain ⟨r⟩ := replace E _ _ w right cut.rest_compact cut.far
  have cover : range l.map ∪ range r.map = stage E x := by
    rw [l.image, r.image, cut.source, ← full E e.1 e.2]
    ac_rfl
  let t := (Interiors.turn E e.1 e.2).toHomeomorph
  have same := preserve c d t l.inj r.inj (same_center E _ _ v left f l)
    (same_center E _ _ w right g r) (l.image.trans f.image.symm) (r.image.trans g.image.symm)
    (cross E _ _ left right f g cut.disjoint cut.near cut.far)
  obtain ⟨G, lg, rg⟩ := sew c d t l.map r.map l.inj r.inj same _ cover
  exact ⟨G, l, r, lg, rg⟩

end Poincare.Radial
