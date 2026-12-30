import Winding

namespace Poincare.Separation
open DifferentialGeometry.Topology Set Extinction
open scoped Real
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

noncomputable def endPoint (b : E.tubes.Boundary) :=
  E.capping.coreInclusion (E.tubes.coreBoundarySphere b midpoint.1)

noncomputable def vertex (a : E.tubes.Index) (s : Bool) :=
  ConnectedComponents.mk (endPoint E (a, s))

-- The lift on the core extends over each cap by its constant boundary value.
theorem cap_height (l : C(M.Carrier, ℝ)) (core : ∀ x : E.tubes.core, Circle.exp (l x.val) = 1) :
    ∃ F : C(E.capped.Carrier, ℝ), (∀ x, Circle.exp (F x) = 1) ∧
      ∀ b, F (endPoint E b) = l (E.tubes.boundarySphere b midpoint.1) := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.tubes.core := E.capping.coreCharts
  let : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) := Handle.closedCellChartedSpaceSucc 2
  let : CompactSpace E.tubes.core := isCompact_iff_compactSpace.mp E.capping.core_compact
  let r : C(E.tubes.core, ℝ) := ⟨l ∘ Subtype.val, l.continuous.comp continuous_subtype_val⟩
  let v := E.capping.coreInclusion
  let g : E.tubes.Boundary → C(ClosedCell 3, ℝ) := fun b =>
    ContinuousMap.const _ (r (E.tubes.coreBoundarySphere b midpoint.1))
  have cover (x) : x ∈ range v ∨ ∃ b, x ∈ range (E.capping.cap b) := by
    rw [← Set.mem_iUnion, ← Set.mem_union, show v = E.capping.coreInclusion from rfl,
      E.capping.exhaustive]
    trivial
  have seam (b : E.tubes.Boundary) (x : E.tubes.core) (y : ClosedCell 3)
      (h : v x = E.capping.cap b y) : r x = g b y := by
    have mem : v x ∈ range E.capping.coreInclusion ∩ range (E.capping.cap b) :=
      ⟨⟨x, rfl⟩, ⟨y, h.symm⟩⟩
    rw [E.capping.core_cap_intersection] at mem
    obtain ⟨z, eq⟩ := mem
    have hx : E.tubes.coreBoundarySphere b z = x := E.capping.core_embedding.isEmbedding.injective eq
    rw [← hx]
    have : SimplyConnectedSpace Neck.S2 := simplyConnectedSpace_sphere_of_two_le (k := 2) (by decide)
    exact Circle.isCoveringMap_exp.const_of_comp
      (r.continuous.comp (E.tubes.coreBoundarySphere b).continuous)
      (fun u w => (core _).trans (core _).symm) z midpoint.1
  obtain ⟨F, base, caps⟩ := glue v E.capping.cap r g E.capping.core_embedding.isEmbedding.injective
    (fun b => (E.capping.cap_embedding b).isEmbedding.injective) E.capping.cap_disjoint cover seam
  refine ⟨F, ?_, fun b => base (E.tubes.coreBoundarySphere b midpoint.1)⟩
  intro x
  rcases cover x with ⟨z, rfl⟩ | ⟨b, y, rfl⟩
  · rw [base]
    exact core z
  · rw [caps]
    exact core (E.tubes.coreBoundarySphere b midpoint.1)

theorem height (a : E.tubes.Index) (h : Trivial (M.component (middle E a)).Carrier) :
    ∃ H : ConnectedComponents E.capped.Carrier → ℝ,
      H (vertex E a false) = 0 ∧ H (vertex E a true) = 2 * π ∧
      ∀ b, b ≠ a → H (vertex E b false) = H (vertex E b true) := by
  obtain ⟨l, core, cross, same⟩ := lifted E a h
  obtain ⟨F, const, ends⟩ := cap_height E l core
  choose rep rep_eq using ConnectedComponents.surjective_coe (α := E.capped.Carrier)
  let H := F ∘ rep
  have eval (b : E.tubes.Index) (s : Bool) :
      H (vertex E b s) = l (E.tubes.tube b (midpoint.1, SphericalTubeSystem.boundaryLevel s)) := by
    refine Eq.trans ?_ (ends (b, s))
    exact Circle.isCoveringMap_exp.constOn_of_comp isPreconnected_connectedComponent
      F.continuous.continuousOn (fun x _ y _ => (const x).trans (const y).symm)
      (ConnectedComponents.coe_eq_coe'.mp (rep_eq (vertex E b s))) mem_connectedComponent
  refine ⟨H, ?_, ?_, ?_⟩
  · rw [eval, cross]
    norm_num [turn, SphericalTubeSystem.boundaryLevel]
  · rw [eval, cross]
    norm_num [turn, SphericalTubeSystem.boundaryLevel]
  · intro b ne
    rw [eval, eval]
    exact same b ne _ _

end Poincare.Separation
