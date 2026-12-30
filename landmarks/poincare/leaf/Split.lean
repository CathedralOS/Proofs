import Terminal
import Joint

namespace Poincare.Leaf
open DifferentialGeometry.Topology Extinction Separation OneTube Set
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (a : E.tubes.Index) (s : Bool)

-- At a leaf, the chosen cap is the only cap on its component. Removing
-- its open interior recovers precisely that component's part of the core.
theorem punctured (endpt : Terminal E a s) :
    puncture E a s = E.capped.componentSet (vertex E a s) ∩ range E.capping.coreInclusion := by
  ext y
  constructor
  · rintro ⟨label, out⟩
    refine ⟨label, ?_⟩
    have cover : y ∈ range E.capping.coreInclusion ∪ ⋃ b, range (E.capping.cap b) := by
      rw [E.capping.exhaustive]
      trivial
    rcases cover with mem | mem
    · exact mem
    obtain ⟨b, z, rfl⟩ := mem_iUnion.mp mem
    have eq : b = (a, s) := endpt b.1 b.2 ((cap_vertex E b z).symm.trans label)
    subst b
    have hz : ‖z.val‖ = 1 := le_antisymm z.property (not_lt.mp fun lt => out ⟨z, lt, rfl⟩)
    let u : Neck.S2 := ⟨z.val, by simpa only [Metric.mem_sphere, dist_zero_right] using hz⟩
    exact ⟨E.tubes.coreBoundarySphere (a, s) (E.capping.attaching (a, s) u),
      (E.capping.boundary_eq (a, s) u).symm⟩
  · rintro ⟨label, x, rfl⟩
    exact ⟨label, outside E x (a, s)⟩

-- The remainder keeps the whole cylinder of the terminal tube, including
-- its boundary sphere on the leaf. Other source components are excluded.
noncomputable def rest : Set M.Carrier :=
  M.componentSet (middle E a) ∩
    ((⋃ b, range (band E b)) ∪
      (Subtype.val : E.tubes.core → M.Carrier) ''
        {x | ConnectedComponents.mk (E.capping.coreInclusion x) ≠ vertex E a s})

theorem compact_rest : CompactSpace (rest E a s) := by
  apply isCompact_iff_compactSpace.mp
  apply IsCompact.inter_left _ (M.isClosed_componentSet _)
  refine (isCompact_iUnion fun b => isCompact_range (band E b).continuous).union ?_
  let : CompactSpace E.tubes.core := isCompact_iff_compactSpace.mp E.capping.core_compact
  have h := ((E.capped.isOpen_componentSet (vertex E a s)).preimage E.capping.coreInclusion.continuous)
  exact h.isClosed_compl.isCompact.image continuous_subtype_val

noncomputable def inner (z : Neck.S2) : puncture E a s := (tip E a (s, z)).2

noncomputable def outer (z : Neck.S2) : rest E a s :=
  ⟨E.tubes.boundarySphere (a, s) z, tube_component E a (z, SphericalTubeSystem.boundaryLevel s),
    Or.inl (Set.mem_iUnion.mpr ⟨a, rim s z, rfl⟩)⟩

theorem split (endpt : Terminal E a s) :
    Nonempty (AdjunctionSpace (inner E a s) (outer E a s) ≃ₜ
      (M.component (middle E a)).Carrier) := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.tubes.core := E.capping.coreCharts
  let : CompactSpace E.tubes.core := isCompact_iff_compactSpace.mp E.capping.core_compact
  let : CompactSpace (rest E a s) := compact_rest E a s
  let : CompactSpace (puncture E a s) := by
    apply isCompact_iff_compactSpace.mp
    rw [punctured E a s endpt]
    exact (isCompact_range E.capping.coreInclusion.continuous).inter_left (E.capped.isClosed_componentSet _)
  have emb := E.capping.core_embedding.isEmbedding
  have mem (p : puncture E a s) : p.val ∈ range E.capping.coreInclusion :=
    ((Set.ext_iff.mp (punctured E a s endpt) p.val).mp p.property).2
  choose r spec using mem
  have cont : Continuous r := by
    rw [emb.continuous_iff]
    exact continuous_subtype_val.congr (fun y => (spec y).symm)
  have tag (p : puncture E a s) :
      ConnectedComponents.mk (E.capping.coreInclusion (r p)) = vertex E a s :=
    (congrArg ConnectedComponents.mk (spec p)).trans p.property.1
  let Y := (M.component (middle E a)).Carrier
  obtain ⟨π, base, ends⟩ := source_map E
  let i : C(puncture E a s, Y) :=
    ⟨fun p => ⟨(r p).val, (base (r p)).symm.trans
      ((congrArg π (tag p)).trans (ends a s))⟩, (continuous_subtype_val.comp cont).subtype_mk _⟩
  let j : C(rest E a s, Y) :=
    ⟨fun p => ⟨p.val, p.property.1⟩, continuous_subtype_val.subtype_mk _⟩
  let f : C(↥(puncture E a s) ⊕ ↥(rest E a s), Y) :=
    ⟨Sum.elim i j, i.continuous.sumElim j.continuous⟩
  have onto : Function.Surjective f := by
    intro x
    by_cases hx : x.val ∈ rest E a s
    · exact ⟨.inr ⟨x.val, hx⟩, rfl⟩
    rcases cover E x.val with ⟨u, hu⟩ | hz
    · have same : ConnectedComponents.mk (E.capping.coreInclusion u) = vertex E a s :=
        by_contra fun ne => hx ⟨x.property, Or.inr ⟨u, ne, hu⟩⟩
      let p : puncture E a s := ⟨E.capping.coreInclusion u, same, outside E u (a, s)⟩
      have eq : r p = u := emb.injective (spec p)
      exact ⟨.inl p, Subtype.ext ((congrArg Subtype.val eq).trans hu)⟩
    · exact (hx ⟨x.property, Or.inl (mem_iUnion.mpr hz)⟩).elim
  have join (z) : i (inner E a s z) = j (outer E a s z) := by
    have same : r (inner E a s z) = E.tubes.coreBoundarySphere (a, s) z :=
      emb.injective ((spec _).trans (attached_eq E a s z))
    exact Subtype.ext (congrArg (fun u : E.tubes.core => u.val) same)
  have cross (p q) (eq : i p = j q) :
      adjunctionCell (inner E a s) (outer E a s) p = adjunctionLower (outer E a s) q := by
    have same : (r p).val = q.val := congrArg (fun y : Y => y.val) eq
    rcases q.property.2 with cyl | ⟨x, hx, he⟩
    · obtain ⟨b, z, hz⟩ := Set.mem_iUnion.mp cyl
      have h : (r p).val = band E b z := same.trans hz.symm
      obtain ⟨t, ht⟩ := seam E (a := b) (z := z) (h ▸ (r p).property)
      have core : r p = E.tubes.coreBoundarySphere (b, t) z.val.1 :=
        Subtype.ext (h.trans (congrArg (band E b) ht))
      have bt := endpt b t ((boundary_vertex E (b, t) z.val.1).symm.trans
        ((congrArg (ConnectedComponents.mk ∘ E.capping.coreInclusion) core.symm).trans (tag p)))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj bt
      have pz : p = inner E b t z.val.1 := Subtype.ext ((spec p).symm.trans
        ((congrArg E.capping.coreInclusion core).trans (attached_eq E b t _).symm))
      have qz : q = outer E b t z.val.1 :=
        Subtype.ext (same.symm.trans (congrArg Subtype.val core))
      rw [pz, qz]
      exact adjunction_coherence _ _ _
    · have h : x = r p := Subtype.ext (he.trans same.symm)
      exact (hx (h.symm ▸ tag p)).elim
  refine realize _ _ f (f.continuous.isClosedMap.isQuotientMap f.continuous onto) join ?_
  rintro (p | p) (q | q) eq
  · have same : r p = r q := Subtype.ext (congrArg (fun y : Y => y.val) eq)
    have equal : p = q := Subtype.ext ((spec p).symm.trans
      ((congrArg E.capping.coreInclusion same).trans (spec q)))
    exact congrArg (adjunctionCell _ _) equal
  · exact cross p q eq
  · exact (cross q p eq.symm).symm
  · exact congrArg (adjunctionLower _) (Subtype.ext (congrArg (fun y : Y => y.val) eq))

end Poincare.Leaf
