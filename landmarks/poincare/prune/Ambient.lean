import Recap

namespace Poincare.Prune
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Set
open DifferentialGeometry.Topology.Manifold.Attachment
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

-- Keep both spaces, identifying their original common core once.
noncomputable abbrev Ambient :=
  AdjunctionSpace (Subtype.val : E.tubes.core → M.Carrier) E.capping.coreInclusion

noncomputable def src : C(M.Carrier, Ambient E) :=
  ⟨adjunctionCell _ E.capping.coreInclusion, continuous_adjunctionCell _ _⟩

noncomputable def dst : C(E.capped.Carrier, Ambient E) :=
  ⟨adjunctionLower E.capping.coreInclusion, continuous_adjunctionLower _ _⟩

section
local instance : CompactSpace E.tubes.core := isCompact_iff_compactSpace.mp E.capping.core_compact
local instance : ChartedSpace (EuclideanHalfSpace 3) E.tubes.core := E.capping.coreCharts

instance ambient_t2 : T2Space (Ambient E) :=
  adjunction_t2Space _ _ Subtype.val_injective E.capping.core_embedding.isEmbedding.injective
    continuous_subtype_val E.capping.coreInclusion.continuous

theorem src_emb : Topology.IsEmbedding (src E) :=
  (isClosedEmbedding_adjunctionCell _ _ Subtype.val_injective
    E.capping.core_embedding.isEmbedding.injective continuous_subtype_val
    E.capping.coreInclusion.continuous).isEmbedding

theorem dst_emb : Topology.IsEmbedding (dst E) :=
  (isClosedEmbedding_adjunctionLower _ _ Subtype.val_injective
    E.capping.core_embedding.isEmbedding.injective continuous_subtype_val
    E.capping.coreInclusion.continuous).isEmbedding

theorem mixed (x y) : src E x = dst E y ↔
    ∃ p : E.tubes.core, p.val = x ∧ E.capping.coreInclusion p = y :=
  adjunction_cell_eq_lower_iff _ _ E.capping.core_embedding.isEmbedding.injective x y

end

theorem common (x : E.tubes.core) : src E x.val = dst E (E.capping.coreInclusion x) :=
  (mixed E _ _).mpr ⟨x, rfl, rfl⟩

noncomputable def strip (a : E.tubes.Index) := (src E).comp (band E a)

noncomputable def port (a : E.tubes.Index) (s : Bool) :=
  (dst E).comp (E.capping.coreInclusion.comp (E.tubes.coreBoundarySphere (a, s)))

noncomputable def ball (a : E.tubes.Index) (s : Bool) := (dst E).comp (E.capping.cap (a, s))

theorem at_end (a : E.tubes.Index) (s : Bool) (p : Neck.S2) :
    strip E a (rim s p) = port E a s p :=
  common E (E.tubes.coreBoundarySphere (a, s) p)

theorem at_cap (a : E.tubes.Index) (s : Bool) (p : Neck.S2) :
    ball E a s (sphereToClosedCell p) = port E a s (E.capping.attaching (a, s) p) :=
  congrArg (dst E) (E.capping.boundary_eq (a, s) p)

theorem strip_emb (a : E.tubes.Index) : Topology.IsEmbedding (strip E a) :=
  (src_emb E).comp ((E.tubes.smooth a).isEmbedding.comp Topology.IsEmbedding.subtypeVal)

theorem ball_emb (a : E.tubes.Index) (s : Bool) : Topology.IsEmbedding (ball E a s) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) := Handle.closedCellChartedSpaceSucc 2
  exact (dst_emb E).comp (E.capping.cap_embedding (a, s)).isEmbedding

theorem disjoint_strips {a b : E.tubes.Index} (ne : a ≠ b) :
    Disjoint (range (strip E a)) (range (strip E b)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p, rfl⟩ ⟨z, eq⟩
  exact Set.disjoint_left.mp (E.tubes.disjoint ne) (Set.mem_range_self p.val)
    ⟨z.val, (src_emb E).injective eq⟩

end Poincare.Prune
