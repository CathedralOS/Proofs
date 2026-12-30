import Quarter
import Near

namespace Poincare.Interiors
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Poincare.Embedding Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

variable (a : E.tubes.Index) (s : Bool)

noncomputable def annulus := (ball E a s).comp ray

theorem collar : Topology.IsEmbedding (annulus E a s) :=
  (ball_emb E a s).comp
    (ray.continuous.isClosedEmbedding ray_injective).isEmbedding

theorem outside_end (p : Neck.S2) :
    annulus E a s (p, outer) = port E a s (E.capping.attaching (a, s) p) := by
  have one : ray (p, outer) = sphereToClosedCell p := Subtype.ext (one_smul ℝ p.val)
  exact (congrArg (ball E a s) one).trans (at_cap E a s p)

theorem outside_meet {A : Set (Ambient E)}
    (meet : range (ball E a s) ∩ A = range (port E a s)) :
    range (annulus E a s) ∩ A = range (port E a s) := by
  ext y
  constructor
  · rintro ⟨⟨z, rfl⟩, h⟩
    exact (Set.ext_iff.mp meet _).mp ⟨⟨ray z, rfl⟩, h⟩
  rintro ⟨p, rfl⟩
  refine ⟨⟨((E.capping.attaching (a, s)).symm p, outer), ?_⟩,
    ((Set.ext_iff.mp meet _).mpr (mem_range_self p)).2⟩
  rw [outside_end, Diffeomorph.apply_symm_apply]

-- The inner boundary used by the connected sum lies in the chart at
-- radius one. The outer boundary is exactly the original attaching port.
structure Marked (x : State E) [ChartedSpace Model (stage E x)] (A : Set (Ambient E))
    (c : BallChart 3 (𝓡 3) (stage E x)) : Prop where
  radius : c.chart.source = Metric.ball 0 4
  embedded : Topology.IsEmbedding (annulus E a s)
  inner_eq : ∀ p, (c.boundaryMap p).val.val = annulus E a s (p, inner)
  outer_eq : ∀ p, annulus E a s (p, outer) = port E a s (E.capping.attaching (a, s) p)
  punctured : range (fun z : c.Punctured => z.val.val) = A ∪ range (annulus E a s)
  seam : range (annulus E a s) ∩ A = range (port E a s)

end Poincare.Interiors
