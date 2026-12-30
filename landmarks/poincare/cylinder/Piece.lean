import Replace
import Half

namespace Poincare.Cylinder
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

variable (a : E.tubes.Index) (s : Bool)

theorem common_end (p : Neck.S2) :
    ∃ z, annulus E a s z = port E a s p ∧ side E a s z = port E a s p := by
  let z : Shell := ((E.capping.attaching (a, s)).symm p, Interiors.outer)
  have h : annulus E a s z = port E a s p :=
    (outside_end E a s z.1).trans (congrArg (port E a s)
      (Diffeomorph.apply_symm_apply _ _))
  exact ⟨z, h, (at_outer E a s z.1).trans h⟩

theorem other_port (z : Shell) : side E a s z ∉ range (port E a (!s)) := by
  rintro ⟨p, hp⟩
  let w : Shell := ((E.capping.attaching (a, !s)).symm p, Interiors.outer)
  have eq : side E a (!s) w = port E a (!s) p :=
    (at_outer E a (!s) w.1).trans ((outside_end E a (!s) w.1).trans
      (congrArg (port E a (!s)) (Diffeomorph.apply_symm_apply _ _)))
  have bad : Interiors.outer = Interiors.inner :=
    ((across E a s z w).mp (eq.trans hp).symm).2.1
  have := congrArg Subtype.val bad
  norm_num [Interiors.inner, Interiors.outer] at this

variable {x : State E} [ChartedSpace Model (stage E x)] {A : Set (Ambient E)}
    {c : BallChart 3 (𝓡 3) (stage E x)}

structure Piece (A : Set (Ambient E)) (c : BallChart 3 (𝓡 3) (stage E x)) where
  map : C(c.Punctured, Ambient E)
  inj : Function.Injective map
  image : range map = A ∪ range (side E a s)
  fixed : ∀ u : c.Punctured, u.val.val ∈ A → map u = u.val.val
  radial : ∀ (u : c.Punctured) z, u.val.val = annulus E a s z → map u = side E a s z

theorem piece (m : Marked E a s x A c) (compact : IsCompact A)
    (meet : range (strip E a) ∩ A = range (port E a s)) :
    Nonempty (Piece E a s A c) := by
  let u : c.Punctured → Ambient E := fun p => p.val.val
  have hu : Topology.IsEmbedding u :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have h₁ (z) (h : annulus E a s z ∈ A) : annulus E a s z = side E a s z := by
    obtain ⟨p, hp⟩ := (Set.ext_iff.mp m.seam _).mp ⟨mem_range_self z, h⟩
    obtain ⟨w, l, r⟩ := common_end E a s p
    obtain rfl := m.embedded.injective (l.trans hp)
    exact l.trans r.symm
  have h₂ (z) (h : side E a s z ∈ A) : annulus E a s z = side E a s z := by
    obtain ⟨p, hp⟩ := (Set.ext_iff.mp meet _).mp ⟨⟨half E a s z, rfl⟩, h⟩
    obtain ⟨w, l, r⟩ := common_end E a s p
    obtain rfl := side_inj E a s (r.trans hp)
    exact l.trans r.symm
  obtain ⟨f, inj, ran, fixed, radial⟩ := substitute hu compact (annulus E a s) (side E a s)
    m.embedded.injective (side_inj E a s) m.punctured h₁ h₂
  exact ⟨⟨f, inj, ran, fixed, radial⟩⟩

theorem boundary (m : Marked E a s x A c) (f : Piece E a s A c) (p : Neck.S2) :
    f.map (c.boundaryMap p) = side E a s (p, Interiors.inner) :=
  f.radial _ _ (m.inner_eq p)

end Poincare.Cylinder
