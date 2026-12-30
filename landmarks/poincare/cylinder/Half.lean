import Level

namespace Poincare.Cylinder
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

variable (a : E.tubes.Index) (s : Bool)

noncomputable def half : C(Shell, Band) :=
  let f : C(Shell, Tube) := ⟨fun z => (E.capping.attaching (a, s) z.1, position s z.2),
    ((E.capping.attaching (a, s)).continuous.comp continuous_fst).prodMk
      ((position s).continuous.comp continuous_snd)⟩
  ⟨fun z => ⟨f z, level_bounds s z.2⟩, f.continuous.subtype_mk (fun z => level_bounds s z.2)⟩

noncomputable def side := (strip E a).comp (half E a s)

theorem side_inj : Function.Injective (side E a s) := by
  intro z w h
  have pair := congrArg Subtype.val ((strip_emb E a).injective h)
  exact Prod.ext ((E.capping.attaching (a, s)).injective (congrArg Prod.fst pair))
    (level_inj s (congrArg (fun q : Tube => q.2.val) pair))

theorem at_outer (p : Neck.S2) :
    side E a s (p, Interiors.outer) = annulus E a s (p, Interiors.outer) := by
  rw [outside_end, ← at_end]
  apply congrArg (strip E a)
  apply Subtype.ext
  refine Prod.ext rfl (Subtype.ext ?_)
  change level s Interiors.outer = (SphericalTubeSystem.boundaryLevel s).val
  cases s <;> norm_num [level, Interiors.outer, SphericalTubeSystem.boundaryLevel]

theorem across (z w : Shell) :
    side E a s z = side E a (!s) w ↔ z.2 = Interiors.inner ∧ w.2 = Interiors.inner ∧
      E.capping.attaching (a, s) z.1 = E.capping.attaching (a, !s) w.1 := by
  constructor
  · intro h
    have pair := congrArg Subtype.val ((strip_emb E a).injective h)
    have lev := (opposite s z.2 w.2).mp (congrArg (fun q : Tube => q.2.val) pair)
    exact ⟨lev.1, lev.2, congrArg Prod.fst pair⟩
  rintro ⟨l, r, dir⟩
  exact congrArg (strip E a)
    (show half E a s z = half E a (!s) w from Subtype.ext
      (Prod.ext dir (Subtype.ext ((opposite s z.2 w.2).mpr ⟨l, r⟩))))

theorem full : range (side E a s) ∪ range (side E a (!s)) = range (strip E a) := by
  ext p
  constructor
  · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact ⟨half E a s z, rfl⟩
    exact ⟨half E a (!s) z, rfl⟩
  rintro ⟨z, rfl⟩
  have mk (t : Bool) (h : z.val.2.val ∈ range (level t)) :
      strip E a z ∈ range (side E a t) := by
    obtain ⟨r, hr⟩ := h
    let p := (E.capping.attaching (a, t)).symm z.val.1
    have eq : half E a t (p, r) = z :=
      Subtype.ext (Prod.ext (Diffeomorph.apply_symm_apply _ _) (Subtype.ext hr))
    exact ⟨(p, r), congrArg (strip E a) eq⟩
  exact (cover_level s _ z.property).imp (mk s) (mk (!s))

end Poincare.Cylinder
