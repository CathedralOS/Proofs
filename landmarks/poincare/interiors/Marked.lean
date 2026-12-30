import Annulus

namespace Poincare.Interiors
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Poincare.Embedding Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

variable (a : E.tubes.Index) (s : Bool) (x : State E) (hx : Good E x) (A : Set (Ambient E))

noncomputable local instance closedBall : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2

-- Puncture by the release's smaller chart, preserving exactly the
-- closed annulus between the new boundary and the old base.
theorem mark (absent : a ∉ x.1) (retainedLabel : vertex E a s ∈ x.2)
    (full : stage E x = A ∪ range (ball E a s))
    (meet : range (ball E a s) ∩ A = range (port E a s)) :
    let _ := Patches.atlas E x hx
    ∃ c : BallChart 3 (𝓡 3) (stage E x), Marked E a s x A c := by
  let _ := Patches.atlas E x hx
  have := Patches.smooth E x hx
  obtain ⟨g, hg, eq⟩ := retained E x hx a s absent retainedLabel
  obtain ⟨c, source, kept, sub, inner_eq⟩ := quarter g hg
  refine ⟨c, source, collar E a s, ?_, outside_end E a s, ?_, outside_meet E a s meet⟩
  · intro p
    exact (congrArg Subtype.val (inner_eq p)).trans (eq _)
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    have hp := (Set.ext_iff.mp full z.val.val).mp z.val.property
    rcases hp with base | ⟨w, hw⟩
    · exact Or.inl base
    have same : g w = z.val := Subtype.ext ((eq w).trans hw)
    have ray_mem := (kept w).mp (show g w ∉ c.chart '' Metric.ball 0 1 by rw [same]; exact z.property)
    obtain ⟨r, rfl⟩ := ray_mem
    exact Or.inr ⟨r, hw⟩
  rintro (base | ⟨w, rfl⟩)
  · have hp := (Set.ext_iff.mp full p).mpr (Or.inl base)
    refine ⟨⟨⟨p, hp⟩, ?_⟩, rfl⟩
    intro bad
    obtain ⟨w, hw⟩ := sub bad
    have eqw : ball E a s w = p := (eq w).symm.trans (congrArg Subtype.val hw)
    have norm := (Stages.cap_boundary E a s A meet w).mp (eqw.symm ▸ base)
    have left : g w ∉ c.chart '' Metric.ball 0 1 := (kept w).mpr
      ((hit_ray w).mpr (by rw [norm]; norm_num))
    exact left (hw.symm ▸ bad)
  · have left := (kept (ray w)).mpr (mem_range_self w)
    exact ⟨⟨g (ray w), left⟩, eq _⟩

/-- info: 'Poincare.Interiors.mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mark

end Poincare.Interiors
