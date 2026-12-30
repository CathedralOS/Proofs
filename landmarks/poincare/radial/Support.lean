import Sew

namespace Poincare.Radial
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

-- The correction has compact support away from the middle sphere.
noncomputable def belt : Set Shell := {z | 1 / 2 ≤ z.2.val}

theorem compact_belt : IsCompact belt :=
  (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).isCompact

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (v : Speed)
    {y : State E} [ChartedSpace Model (stage E y)] {A : Set (Ambient E)}
    {c : BallChart 3 (𝓡 3) (stage E y)}

noncomputable def region : Set (Ambient E) := side E a s '' belt

theorem compact_region : IsCompact (region E a s) :=
  compact_belt.image (side E a s).continuous

theorem port_mem : range (port E a s) ⊆ region E a s := by
  rintro _ ⟨p, rfl⟩
  let w := (E.capping.attaching (a, s)).symm p
  refine ⟨(w, Interiors.outer), show (1 : ℝ) / 2 ≤ 1 from by norm_num, ?_⟩
  rw [at_outer, outside_end, Diffeomorph.apply_symm_apply]

theorem unaffected (m : Marked E a s y A c)
    (f : Cylinder.Piece E a s A c) (g : Revised E a s v A c)
    (u : c.Punctured) (h : f.map u ∉ region E a s) : g.map u = f.map u := by
  have hit := (Set.ext_iff.mp m.punctured u.val.val).mp ⟨u, rfl⟩
  rcases hit with b | ⟨z, hz⟩
  · rw [g.base _ b, f.fixed _ b]
  have small : z.2.val ≤ 1 / 2 :=
    le_of_not_ge fun big => h ⟨z, big, (f.radial u z hz.symm).symm⟩
  rw [g.radial u z hz.symm, f.radial u z hz.symm, fixed _ _ small]

theorem port_agree (m : Marked E a s y A c)
    (f : Cylinder.Piece E a s A c) (g : Revised E a s v A c)
    (u : c.Punctured) (h : g.map u ∈ range (port E a s)) : g.map u = f.map u := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨p, hp, base⟩ := outer_point E a s m w
  have same : c.interiorToPunctured p = u :=
    g.inj ((g.base _ base).trans (hp.trans hw))
  rw [← same, g.base _ base, f.fixed _ base]

-- Being a local diffeomorphism is preserved by agreement on a
-- neighborhood. We use this where the correction is inactive.
theorem outside {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace Model X] [ChartedSpace Model Y] {f g : X → Y}
    (p : X) (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f p)
    (agree : g =ᶠ[𝓝 p] f) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g p := by
  obtain ⟨O, cover, ho, hp⟩ := mem_nhds_iff.mp agree
  obtain ⟨k, hk, eq⟩ := hf
  exact ⟨narrow k O ho, ⟨hk, hp⟩, fun x hx => (show g x = f x from cover hx.2).trans (eq hx.1)⟩

end Poincare.Radial
