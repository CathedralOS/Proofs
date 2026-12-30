import Ambient

namespace Poincare.Prune
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Set
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

abbrev Nodes := Set (ConnectedComponents E.capped.Carrier)
abbrev Edges := Set E.tubes.Index
variable (D : Edges E) (V : Nodes E)

-- Keep the core and the caps of inactive edges. Restrict to the remaining
-- labels only after making this choice.
def stays : Set E.capped.Carrier :=
  range E.capping.coreInclusion ∪
    ⋃ b : {i // i ∉ D}, ⋃ t, range (E.capping.cap (b.val, t))

noncomputable def plate : Set (Ambient E) :=
  dst E '' ((ConnectedComponents.mk ⁻¹' V) ∩ stays E D)

noncomputable def bands : Set (Ambient E) := ⋃ b : D, range (strip E b.val)

noncomputable def space := plate E D V ∪ bands E D

theorem plate_compact : IsCompact (plate E D V) := by
  let : DiscreteTopology (ConnectedComponents E.capped.Carrier) :=
    ConnectedComponents.discreteTopology_iff.mpr fun y => by
      rw [← E.capped.componentSet_mk]
      exact E.capped.isOpen_componentSet _
  let : CompactSpace E.tubes.core := isCompact_iff_compactSpace.mp E.capping.core_compact
  have h : IsCompact (stays E D) := (isCompact_range E.capping.coreInclusion.continuous).union
    (isCompact_iUnion fun b : {i // i ∉ D} => isCompact_iUnion fun t =>
      isCompact_range (E.capping.cap (b.val, t)).continuous)
  exact (h.inter_left ((isClosed_discrete V).preimage ConnectedComponents.continuous_coe)).image
    (dst E).continuous

theorem bands_compact : IsCompact (bands E D) :=
  isCompact_iUnion fun b : D => isCompact_range (strip E b.val).continuous

theorem space_compact : IsCompact (space E D V) :=
  (plate_compact E D V).union (bands_compact E D)

theorem core_stays {y} (hy : y ∈ stays E D) {b : E.tubes.Index} (hb : b ∈ D)
    (t : Bool) (hit : y ∈ range (E.capping.cap (b, t))) :
    y ∈ range E.capping.coreInclusion := by
  rcases hy with core | caps
  · exact core
  obtain ⟨c, hc⟩ := mem_iUnion.mp caps
  obtain ⟨r, hr⟩ := mem_iUnion.mp hc
  have ne : (c.val, r) ≠ (b, t) := fun e => c.property ((show b = c.val from (congrArg Prod.fst e).symm) ▸ hb)
  exact (Set.disjoint_left.mp (E.capping.cap_disjoint ne) hr hit).elim

theorem plate_core (x : E.tubes.core) (hv : ConnectedComponents.mk (E.capping.coreInclusion x) ∈ V) :
    dst E (E.capping.coreInclusion x) ∈ plate E D V :=
  ⟨_, ⟨hv, Or.inl (mem_range_self x)⟩, rfl⟩

-- At the start all local caps are absent and the cylinders are present.
theorem initial (a : E.tubes.Index) :
    space E (localTubes E a) (associated E (middle E a)) =
      src E '' M.componentSet (middle E a) := by
  obtain ⟨π, core, ends⟩ := source_map E
  ext p
  constructor
  · rintro (⟨y, ⟨⟨x, hx, eq⟩, keep⟩, rfl⟩ | band)
    · have origin : π (ConnectedComponents.mk y) = middle E a :=
        (congrArg π eq.symm).trans ((core x).trans hx)
      rcases keep with ⟨z, rfl⟩ | caps
      · exact ⟨z.val, (core z).symm.trans origin, common E z⟩
      obtain ⟨b, hb⟩ := mem_iUnion.mp caps
      obtain ⟨t, z, rfl⟩ := mem_iUnion.mp hb
      exact (b.property ((ends b.val t).symm.trans
        ((congrArg π (cap_vertex E (b.val, t) z).symm).trans origin))).elim
    · obtain ⟨b, z, rfl⟩ := mem_iUnion.mp band
      exact ⟨_, (tube_component E b.val z.val).trans b.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rcases cover E x with ⟨u, rfl⟩ | ⟨b, z, rfl⟩
    · rw [common]
      exact Or.inl (plate_core E _ _ u ⟨u, hx, rfl⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨b, (tube_component E b z.val).symm.trans hx⟩, z, rfl⟩)

theorem last (K : ConnectedComponents E.capped.Carrier) :
    space E ∅ {K} = dst E '' E.capped.componentSet K := by
  have all : stays E ∅ = univ := by
    apply eq_univ_of_forall
    intro y
    have hy : y ∈ range E.capping.coreInclusion ∪ ⋃ b, range (E.capping.cap b) :=
      E.capping.exhaustive.symm ▸ mem_univ y
    rcases hy with h | h
    · exact Or.inl h
    obtain ⟨⟨b, t⟩, hb⟩ := mem_iUnion.mp h
    exact Or.inr (mem_iUnion.mpr ⟨⟨b, by simp⟩, mem_iUnion.mpr ⟨t, hb⟩⟩)
  have none : bands E ∅ = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => by
      obtain ⟨i, _⟩ := mem_iUnion.mp h
      exact i.property
  rw [space, none, union_empty, plate, all, inter_univ]
  rfl

end Poincare.Prune
