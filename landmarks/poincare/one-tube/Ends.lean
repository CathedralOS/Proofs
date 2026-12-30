import Bridge

namespace Poincare.OneTube
open DifferentialGeometry.Topology Extinction Separation Set
universe u

-- Restrict to the central closed cylinder, so intersections with the core are
-- precisely the two end spheres.
abbrev Band := {z : Tube // z.2.val ∈ Icc (-1 : ℝ) 1}

instance bandCompact : CompactSpace Band :=
  isCompact_iff_compactSpace.mp
    (isClosed_Icc.preimage (continuous_subtype_val.comp continuous_snd)).isCompact

noncomputable def rim (s : Bool) (p : Neck.S2) : Band :=
  ⟨(p, SphericalTubeSystem.boundaryLevel s), by cases s <;>
    norm_num [SphericalTubeSystem.boundaryLevel, Set.mem_Icc]⟩

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

def Single (a : E.tubes.Index) : Prop := ∀ b, middle E b = middle E a → b = a

noncomputable def band (a : E.tubes.Index) : C(Band, M.Carrier) :=
  ⟨E.tubes.tube a ∘ Subtype.val, (E.tubes.tube a).continuous.comp continuous_subtype_val⟩

theorem seam {a : E.tubes.Index} {z : Band} (mem : band E a z ∈ E.tubes.core) :
    ∃ s, z = rim s z.val.1 := by
  by_cases h : z.val.2.val = -1
  · exact ⟨false, Subtype.ext (Prod.ext rfl (Subtype.ext h))⟩
  by_cases k : z.val.2.val = 1
  · exact ⟨true, Subtype.ext (Prod.ext rfl (Subtype.ext k))⟩
  exact (mem (mem_iUnion.mpr ⟨a, z.val,
    ⟨lt_of_le_of_ne z.property.1 (Ne.symm h), lt_of_le_of_ne z.property.2 k⟩, rfl⟩)).elim

theorem cover (x : M.Carrier) :
    x ∈ range (Subtype.val : E.tubes.core → M.Carrier) ∨ ∃ a, x ∈ range (band E a) := by
  by_cases h : x ∈ ⋃ a, E.tubes.removedBand a
  · obtain ⟨a, z, ⟨lo, hi⟩, hz⟩ := mem_iUnion.mp h
    exact Or.inr ⟨a, ⟨z, lo.le, hi.le⟩, hz⟩
  · exact Or.inl ⟨⟨x, h⟩, rfl⟩

theorem boundary_vertex (b : E.tubes.Boundary) (z : Neck.S2) :
    ConnectedComponents.mk (E.capping.coreInclusion (E.tubes.coreBoundarySphere b z)) =
      vertex E b.1 b.2 := by
  have : SimplyConnectedSpace Neck.S2 := simplyConnectedSpace_sphere_of_two_le (k := 2) (by decide)
  exact congrArg (E.capping.coreInclusion.continuous.comp
    (E.tubes.coreBoundarySphere b).continuous).connectedComponentsMap
    (Subsingleton.elim (ConnectedComponents.mk z) (ConnectedComponents.mk midpoint.1))

theorem cap_vertex (b : E.tubes.Boundary) (z : ClosedCell 3) :
    ConnectedComponents.mk (E.capping.cap b z) = vertex E b.1 b.2 := by
  have h := congrArg (E.capping.cap b).continuous.connectedComponentsMap
    (Subsingleton.elim (ConnectedComponents.mk z) (ConnectedComponents.mk (sphereToClosedCell midpoint.1)))
  exact h.trans ((congrArg ConnectedComponents.mk (E.capping.boundary_eq b midpoint.1)).trans
    (boundary_vertex E b _))

-- Capping a core cannot join two different source components.
theorem source_map :
    ∃ p : ConnectedComponents E.capped.Carrier → ConnectedComponents M.Carrier,
      (∀ x : E.tubes.core, p (ConnectedComponents.mk (E.capping.coreInclusion x)) =
        ConnectedComponents.mk x.val) ∧ ∀ a s, p (vertex E a s) = middle E a := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.tubes.core := E.capping.coreCharts
  let : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) := Handle.closedCellChartedSpaceSucc 2
  let : CompactSpace E.tubes.core := isCompact_iff_compactSpace.mp E.capping.core_compact
  let v := E.capping.coreInclusion
  let f : C(E.tubes.core, ConnectedComponents M.Carrier) :=
    ⟨ConnectedComponents.mk ∘ Subtype.val, ConnectedComponents.continuous_coe.comp continuous_subtype_val⟩
  let g : E.tubes.Boundary → C(ClosedCell 3, ConnectedComponents M.Carrier) :=
    fun b => ContinuousMap.const _ (middle E b.1)
  have exhaustive (x) : x ∈ range v ∨ ∃ b, x ∈ range (E.capping.cap b) := by
    rw [← Set.mem_iUnion, ← Set.mem_union, show v = E.capping.coreInclusion from rfl,
      E.capping.exhaustive]
    trivial
  have agree (b : E.tubes.Boundary) (x : E.tubes.core) (z : ClosedCell 3)
      (h : v x = E.capping.cap b z) : f x = g b z := by
    have mem : v x ∈ range E.capping.coreInclusion ∩ range (E.capping.cap b) :=
      ⟨⟨x, rfl⟩, ⟨z, h.symm⟩⟩
    rw [E.capping.core_cap_intersection] at mem
    obtain ⟨u, eq⟩ := mem
    have hx : E.tubes.coreBoundarySphere b u = x := E.capping.core_embedding.isEmbedding.injective eq
    rw [← hx]
    exact tube_component E b.1 (u, SphericalTubeSystem.boundaryLevel b.2)
  obtain ⟨F, base, _⟩ := glue v E.capping.cap f g E.capping.core_embedding.isEmbedding.injective
    (fun b => (E.capping.cap_embedding b).isEmbedding.injective) E.capping.cap_disjoint exhaustive agree
  refine ⟨F.continuous.connectedComponentsLift, base, fun a s => ?_⟩
  exact (base (E.tubes.coreBoundarySphere (a, s) midpoint.1)).trans
    (tube_component E a (midpoint.1, SphericalTubeSystem.boundaryLevel s))

theorem touched (a : E.tubes.Index) (x : E.tubes.core)
    (hx : ConnectedComponents.mk x.val = middle E a) :
    ∃ b s, vertex E b s = ConnectedComponents.mk (E.capping.coreInclusion x) := by
  classical
  by_contra absent
  let K := ConnectedComponents.mk (E.capping.coreInclusion x)
  let : DiscreteTopology (ConnectedComponents E.capped.Carrier) :=
    ConnectedComponents.discreteTopology_iff.mpr fun y => by
      rw [← E.capped.componentSet_mk]
      exact E.capped.isOpen_componentSet _
  let detect := fun k => decide (k = K)
  let f : C(E.tubes.core, Bool) :=
    ⟨detect ∘ ConnectedComponents.mk ∘ E.capping.coreInclusion,
      (continuous_of_discreteTopology (f := detect)).comp
        (ConnectedComponents.continuous_coe.comp E.capping.coreInclusion.continuous)⟩
  let v : C(E.tubes.core, M.Carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : E.tubes.Index → C(Band, Bool) := fun _ => ContinuousMap.const _ false
  have agree (b : E.tubes.Index) (u : E.tubes.core) (z : Band) (hz : v u = band E b z) :
      f u = g b z := by
    obtain ⟨s, hs⟩ := seam E (a := b) (z := z) (hz ▸ (show v u ∈ E.tubes.core from u.property))
    have eq : u = E.tubes.coreBoundarySphere (b, s) z.val.1 := Subtype.ext (hz.trans (congrArg _ hs))
    rw [eq]
    change decide (ConnectedComponents.mk (E.capping.coreInclusion _) = K) = false
    rw [boundary_vertex]
    exact decide_eq_false (fun e => absent ⟨b, s, e⟩)
  have disj : Pairwise fun i j => Disjoint (range (band E i)) (range (band E j)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨u, rfl⟩ ⟨z, hz⟩
    exact Set.disjoint_left.mp (E.tubes.disjoint ne) (mem_range_self u.val) ⟨z.val, hz⟩
  let : CompactSpace E.tubes.core := isCompact_iff_compactSpace.mp E.capping.core_compact
  obtain ⟨F, core, tubes⟩ := glue v (band E) f g Subtype.val_injective
    (fun i => (E.tubes.smooth i).isEmbedding.injective.comp Subtype.val_injective) disj (cover E) agree
  have eq : f x = false := (core x).symm.trans
    ((congrArg F.continuous.connectedComponentsLift hx).trans
      (tubes a ⟨midpoint, by simp [Extinction.midpoint]⟩))
  exact (by decide : true ≠ false) ((show f x = true from decide_eq_true (Eq.refl K)).symm.trans eq)

-- The same set as SphericalCutCapTransition.cappedCutComponents in CutCapReconstruction.
def associated (C : ConnectedComponents M.Carrier) : Set (ConnectedComponents E.capped.Carrier) :=
  {D | ∃ x : E.tubes.core, ConnectedComponents.mk x.val = C ∧
    ConnectedComponents.mk (E.capping.coreInclusion x) = D}

theorem components (a : E.tubes.Index) (only : Single E a) :
    associated E (middle E a) = range (vertex E a) := by
  ext K
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨b, s, hs⟩ := touched E a x hx
    obtain ⟨p, base, ends⟩ := source_map E
    have eq := only b ((ends b s).symm.trans ((congrArg p hs).trans ((base x).trans hx)))
    exact ⟨s, eq ▸ hs⟩
  · rintro ⟨s, rfl⟩
    exact ⟨E.tubes.coreBoundarySphere (a, s) midpoint.1,
      tube_component E a (midpoint.1, SphericalTubeSystem.boundaryLevel s), rfl⟩

theorem two_components (a : E.tubes.Index) (only : Single E a)
    (h : Trivial (M.component (middle E a)).Carrier) :
    associated E (middle E a) = {vertex E a false, vertex E a true} ∧
      vertex E a false ≠ vertex E a true := by
  refine ⟨?_, distinct E a h⟩
  rw [components E a only]
  ext K
  simp

end Poincare.OneTube
