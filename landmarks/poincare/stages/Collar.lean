import Retract

namespace Poincare.Stages
open DifferentialGeometry.Topology Extinction Separation OneTube Set

-- Collapse the closed cylinder to its end on B. This is well defined
-- precisely because the intersection is that end sphere. Restrict the
-- collapse to the open set obtained by excluding the opposite base.
theorem collapse {X : Type*} [TopologicalSpace X] [T2Space X]
    (Y A B : Set X) (j : C(Band, X)) (s : Bool) (emb : Topology.IsEmbedding j)
    (compact : IsCompact B) (apart : Disjoint A B)
    (source : Y = A ∪ B ∪ range j)
    (meet : range j ∩ B = range (j ∘ rim s)) (h : Simple ↥(Y \ A)) : Simple B := by
  let Z := B ∪ range j
  let : CompactSpace B := isCompact_iff_compactSpace.mp compact
  let i : C(B, Z) := ⟨fun x => ⟨x.val, Or.inl x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let f : C(Band, Z) :=
    ⟨fun z => ⟨j z, Or.inr (mem_range_self z)⟩, j.continuous.subtype_mk _⟩
  have rim_mem (p) : j (rim s p) ∈ B :=
    ((Set.ext_iff.mp meet _).mpr (mem_range_self p)).2
  have hc : Continuous (rim s) := (continuous_id.prodMk continuous_const).subtype_mk _
  let g : C(Band, B) :=
    ⟨fun z => ⟨_, rim_mem z.val.1⟩,
      (j.continuous.comp (hc.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk _⟩
  have hi : Function.Injective i := fun _ _ e => Subtype.ext (congrArg (fun x : Z => x.val) e)
  have hf : Function.Injective f := fun _ _ e => emb.injective (congrArg Subtype.val e)
  have cover (x : Z) : x ∈ range i ∨ ∃ _ : Unit, x ∈ range f := by
    rcases x.property with hx | ⟨z, hz⟩
    · exact Or.inl ⟨⟨x.val, hx⟩, rfl⟩
    · exact Or.inr ⟨(), z, Subtype.ext hz⟩
  have agree (x : B) (z : Band) (eq : i x = f z) : x = g z := by
    have he : x.val = j z := congrArg (fun y : Z => y.val) eq
    have mem : j z ∈ range j ∩ B := ⟨mem_range_self _, he ▸ x.property⟩
    rw [meet] at mem
    obtain ⟨p, hp⟩ := mem
    have hz : rim s p = z := emb.injective hp
    subst z
    exact Subtype.ext he
  obtain ⟨r, left, _⟩ := glue i (fun _ : Unit => f) (ContinuousMap.id B) (fun _ => g)
    hi (fun _ => hf) (fun _ _ ne => (ne (Subsingleton.elim _ _)).elim)
    cover (fun _ => agree)
  have inc : B ⊆ Y \ A := by
    intro x hx
    rw [source]
    exact ⟨Or.inl (Or.inr hx), fun ha => Set.disjoint_left.mp apart ha hx⟩
  have sub : Y \ A ⊆ Z := by
    rw [source]
    rintro x ⟨(ha | hb) | hj, ne⟩
    · exact (ne ha).elim
    · exact Or.inl hb
    · exact Or.inr hj
  exact retract ⟨Set.inclusion inc, continuous_inclusion inc⟩
    (r.comp ⟨Set.inclusion sub, continuous_inclusion sub⟩) left h

-- A compact quotient of the locally path connected base and the ball
-- supplies local path connectivity for the next use of van Kampen.
theorem fill {X : Type*} [TopologicalSpace X] [T2Space X]
    (A : Set X) (j : C(Recap.Ball, X)) (emb : Topology.IsEmbedding j)
    (compact : IsCompact A) (seam : ∀ z, j z ∈ A ↔ ‖z.val‖ = 1)
    (h : Simple A) : Simple ↥(A ∪ range j) := by
  let Z := A ∪ range j
  let : CompactSpace A := isCompact_iff_compactSpace.mp compact
  let : LocallyPathConnectedSpace A := h.localPaths
  let : LocallyPathConnectedSpace Recap.Ball := by
    let : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) := Handle.closedCellChartedSpaceSucc 2
    exact ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) (ClosedCell 3)
  let i : C(A, Z) := ⟨fun x => ⟨x.val, Or.inl x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let f : C(Recap.Ball, Z) :=
    ⟨fun z => ⟨j z, Or.inr (mem_range_self z)⟩, j.continuous.subtype_mk _⟩
  have cover (x : Z) : x ∈ range i ∨ x ∈ range f := by
    rcases x.property with hx | ⟨z, hz⟩
    · exact Or.inl ⟨⟨x.val, hx⟩, rfl⟩
    · exact Or.inr ⟨z, Subtype.ext hz⟩
  have hi : Topology.IsEmbedding i :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp Topology.IsEmbedding.subtypeVal
  have hf : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.of_comp_iff.mp emb
  have attached (z) : f z ∈ range i ↔ ‖z.val‖ = 1 := by
    rw [← seam]
    constructor
    · rintro ⟨x, eq⟩
      have same : x.val = j z := congrArg (fun y : Z => y.val) eq
      exact same ▸ x.property
    · exact fun hz => ⟨⟨_, hz⟩, rfl⟩
  let F : Recap.Filling Z := ⟨range i, isCompact_range i.continuous, f, hf, cover, attached⟩
  let p : C(A ⊕ Recap.Ball, Z) := ⟨Sum.elim i f, i.continuous.sumElim f.continuous⟩
  have onto : Function.Surjective p := by
    intro x
    rcases cover x with ⟨u, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨.inl u, rfl⟩
    · exact ⟨.inr z, rfl⟩
  exact ⟨(p.continuous.isClosedMap.isQuotientMap p.continuous onto).locallyPathConnectedSpace,
    F.simple (transport hi.toHomeomorph h).simple⟩

end Poincare.Stages
