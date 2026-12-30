import Shell

namespace Poincare.Radial
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (v : Speed)
    {y : State E} [ChartedSpace Model (stage E y)] {A : Set (Ambient E)}
    {c : BallChart 3 (𝓡 3) (stage E y)}

structure Revised (A : Set (Ambient E)) (c : BallChart 3 (𝓡 3) (stage E y)) where
  map : C(c.Punctured, Ambient E)
  inj : Function.Injective map
  image : range map = A ∪ range (side E a s)
  base : ∀ u : c.Punctured, u.val.val ∈ A → map u = u.val.val
  radial : ∀ (u : c.Punctured) z, u.val.val = annulus E a s z →
    map u = side E a s (slide v z)

theorem replace (m : Marked E a s y A c) (compact : IsCompact A)
    (meet : range (strip E a) ∩ A = range (port E a s)) :
    Nonempty (Revised E a s v A c) := by
  let q : C(Shell, Ambient E) :=
    (side E a s).comp ⟨slide v, (slide v).continuous⟩
  have inj : Function.Injective q := (side_inj E a s).comp (slide v).injective
  have ends (p : Neck.S2) : ∃ z, annulus E a s z = port E a s p ∧ q z = port E a s p := by
    let d := (E.capping.attaching (a, s)).symm p
    have h : annulus E a s (d, Interiors.outer) = port E a s p :=
      (m.outer_eq d).trans (congrArg (port E a s) (Diffeomorph.apply_symm_apply _ _))
    refine ⟨_, h, ?_⟩
    change side E a s (slide v (d, Interiors.outer)) = _
    rw [rim, at_outer, h]
  have left (z) (h : annulus E a s z ∈ A) : annulus E a s z = q z := by
    obtain ⟨p, hp⟩ := (Set.ext_iff.mp m.seam _).mp ⟨mem_range_self z, h⟩
    obtain ⟨w, l, r⟩ := ends p
    obtain rfl := m.embedded.injective (l.trans hp)
    exact l.trans r.symm
  have right (z) (h : q z ∈ A) : annulus E a s z = q z := by
    obtain ⟨p, hp⟩ := (Set.ext_iff.mp meet _).mp ⟨⟨half E a s (slide v z), rfl⟩, h⟩
    obtain ⟨w, l, r⟩ := ends p
    obtain rfl := inj (r.trans hp)
    exact l.trans r.symm
  have emb : Topology.IsEmbedding (fun p : c.Punctured => p.val.val) :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  obtain ⟨f, hf, ran, base, rad⟩ := substitute emb compact (annulus E a s) q
    m.embedded.injective inj m.punctured left right
  have eq : range q = range (side E a s) := (slide v).surjective.range_comp (side E a s)
  rw [eq] at ran
  exact ⟨⟨f, hf, ran, base, rad⟩⟩

theorem same_center (m : Marked E a s y A c)
    (f : Cylinder.Piece E a s A c) (g : Revised E a s v A c) (z : Neck.S2) :
    g.map (c.boundaryMap z) = f.map (c.boundaryMap z) := by
  rw [g.radial _ _ (m.inner_eq z), f.radial _ _ (m.inner_eq z)]
  exact congrArg _ (fixed _ _ (by norm_num [Interiors.inner]))

end Poincare.Radial
