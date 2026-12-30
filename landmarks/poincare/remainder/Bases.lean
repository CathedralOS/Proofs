import Open

namespace Poincare.Remainder
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Set
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (a : E.tubes.Index) (s : Bool)

-- Leave out just one closed cylinder. The two bases contain its end
-- spheres, and the second also includes all the other cylinders.
def tipBase : Set M.Carrier :=
  (Subtype.val : E.tubes.core → M.Carrier) ''
    {x | ConnectedComponents.mk (E.capping.coreInclusion x) = vertex E a s}

noncomputable def trunk : Set M.Carrier :=
  (⋃ b : {i : E.tubes.Index // i ≠ a}, range (band E b.val)) ∪
    (Subtype.val : E.tubes.core → M.Carrier) ''
      {x | ConnectedComponents.mk (E.capping.coreInclusion x) ≠ vertex E a s}

theorem closed_tip : IsClosed (tipBase E a s) := by
  let : CompactSpace E.tubes.core := isCompact_iff_compactSpace.mp E.capping.core_compact
  exact (((E.capped.isClosed_componentSet (vertex E a s)).preimage
    E.capping.coreInclusion.continuous).isCompact.image continuous_subtype_val).isClosed

theorem closed_trunk : IsClosed (trunk E a s) := by
  let : CompactSpace E.tubes.core := isCompact_iff_compactSpace.mp E.capping.core_compact
  apply IsCompact.isClosed
  exact (isCompact_iUnion fun b : {i : E.tubes.Index // i ≠ a} => isCompact_range (band E b.val).continuous).union
    (((E.capped.isOpen_componentSet (vertex E a s)).preimage
      E.capping.coreInclusion.continuous).isClosed_compl.isCompact.image continuous_subtype_val)

theorem tip_meets {b : E.tubes.Index} {z : Band} (leaf : Terminal E a s)
    (mem : band E b z ∈ tipBase E a s) : b = a ∧ z = rim s z.val.1 := by
  obtain ⟨x, hx, eq⟩ := mem
  obtain ⟨t, ht⟩ := seam E (a := b) (z := z) (eq ▸ x.property)
  have core : x = E.tubes.coreBoundarySphere (b, t) z.val.1 :=
    Subtype.ext (eq.trans (congrArg (band E b) ht))
  have bt := leaf b t ((boundary_vertex E (b, t) z.val.1).symm.trans
    ((congrArg (ConnectedComponents.mk ∘ E.capping.coreInclusion) core.symm).trans hx))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj bt
  exact ⟨rfl, ht⟩

theorem rim_tip (z : Neck.S2) : band E a (rim s z) ∈ tipBase E a s :=
  ⟨E.tubes.coreBoundarySphere (a, s) z, boundary_vertex E (a, s) z, rfl⟩

theorem disjoint_bases (leaf : Terminal E a s) :
    Disjoint (tipBase E a s) (trunk E a s) := by
  apply Set.disjoint_left.mpr
  rintro x hx (bands | ⟨u, hu, rfl⟩)
  · obtain ⟨b, z, rfl⟩ := Set.mem_iUnion.mp bands
    exact b.property (tip_meets E a s leaf hx).1
  · obtain ⟨v, hv, eq⟩ := hx
    exact hu ((congrArg (ConnectedComponents.mk ∘ E.capping.coreInclusion)
      (Subtype.ext eq : v = u).symm).trans hv)

theorem trunk_meets {z : Band} (leaf : Terminal E a s)
    (mem : band E a z ∈ trunk E a s) : z = rim (!s) z.val.1 := by
  rcases mem with bands | ⟨u, h, eq⟩
  · obtain ⟨b, v, hv⟩ := Set.mem_iUnion.mp bands
    exact (Set.disjoint_left.mp (E.tubes.disjoint b.property)
      (Set.mem_range_self v.val) ⟨z.val, hv.symm⟩).elim
  obtain ⟨t, ht⟩ := seam E (a := a) (z := z) (eq ▸ u.property)
  by_cases same : t = s
  · subst t
    have mem := (ht.symm ▸ rim_tip E a s z.val.1 : band E a z ∈ tipBase E a s)
    exact (Set.disjoint_left.mp (disjoint_bases E a s leaf) mem (Or.inr ⟨u, h, eq⟩)).elim
  have opp : t = !s := by revert same; cases t <;> cases s <;> simp
  exact opp ▸ ht

theorem open_overlap : M.componentSet (middle E a) \ (tipBase E a s ∪ trunk E a s) =
    E.tubes.removedBand a := by
  ext x
  constructor
  · rintro ⟨_, out⟩
    by_contra miss
    have core : x ∈ E.tubes.core := by
      intro mem
      obtain ⟨b, hit⟩ := Set.mem_iUnion.mp mem
      by_cases eq : b = a
      · exact miss (eq ▸ hit)
      obtain ⟨z, ⟨lo, hi⟩, hz⟩ := hit
      exact out (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨b, eq⟩, ⟨z, lo.le, hi.le⟩, hz⟩)))
    by_cases label : ConnectedComponents.mk (E.capping.coreInclusion ⟨x, core⟩) = vertex E a s
    · exact out (Or.inl ⟨⟨x, core⟩, label, rfl⟩)
    · exact out (Or.inr (Or.inr ⟨⟨x, core⟩, label, rfl⟩))
  · rintro ⟨z, hz, rfl⟩
    have away : E.tubes.tube a z ∉ E.tubes.core :=
      fun mem => mem (Set.mem_iUnion.mpr ⟨a, z, hz, rfl⟩)
    refine ⟨tube_component E a z, ?_⟩
    rintro (⟨u, _, eq⟩ | bands | ⟨u, _, eq⟩)
    · exact away (eq ▸ u.property)
    · obtain ⟨b, v, hv⟩ := Set.mem_iUnion.mp bands
      exact Set.disjoint_left.mp (E.tubes.disjoint b.property)
        (Set.mem_range_self v.val) ⟨z, hv.symm⟩
    · exact away (eq ▸ u.property)

theorem rest_eq : rest E a s =
    (M.componentSet (middle E a) ∩ trunk E a s) ∪ range (band E a) := by
  ext x
  constructor
  · rintro ⟨hx, bands | core⟩
    · obtain ⟨b, hb⟩ := Set.mem_iUnion.mp bands
      by_cases eq : b = a
      · exact Or.inr (eq ▸ hb)
      exact Or.inl ⟨hx, Or.inl (Set.mem_iUnion.mpr ⟨⟨b, eq⟩, hb⟩)⟩
    · exact Or.inl ⟨hx, Or.inr core⟩
  · rintro (⟨hx, bands | core⟩ | ⟨z, rfl⟩)
    · obtain ⟨b, hb⟩ := Set.mem_iUnion.mp bands
      exact ⟨hx, Or.inl (Set.mem_iUnion.mpr ⟨b.val, hb⟩)⟩
    · exact ⟨hx, Or.inr core⟩
    · exact ⟨tube_component E a z.val, Or.inl (Set.mem_iUnion.mpr ⟨a, Set.mem_range_self z⟩)⟩

end Poincare.Remainder
