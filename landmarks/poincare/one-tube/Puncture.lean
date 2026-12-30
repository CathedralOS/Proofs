import Ends

namespace Poincare.OneTube
open DifferentialGeometry.Topology Extinction Separation Set
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

-- Remove precisely the open cap. Both remaining boundary spheres are retained.
noncomputable def puncture (a : E.tubes.Index) (s : Bool) : Set E.capped.Carrier :=
  E.capped.componentSet (vertex E a s) \
    E.capping.cap (a, s) '' {z : ClosedCell 3 | ‖z.val‖ < 1}

noncomputable def attached (a : E.tubes.Index) (s : Bool) (z : Neck.S2) : E.capped.Carrier :=
  E.capping.cap (a, s) (sphereToClosedCell ((E.capping.attaching (a, s)).symm z))

theorem attached_eq (a : E.tubes.Index) (s : Bool) (z : Neck.S2) :
    attached E a s z = E.capping.coreInclusion (E.tubes.coreBoundarySphere (a, s) z) := by
  unfold attached
  rw [E.capping.boundary_eq, Diffeomorph.apply_symm_apply]

theorem outside (x : E.tubes.core) (b : E.tubes.Boundary) :
    E.capping.coreInclusion x ∉ E.capping.cap b '' {z : ClosedCell 3 | ‖z.val‖ < 1} := by
  let : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) := Handle.closedCellChartedSpaceSucc 2
  rintro ⟨z, hz, eq⟩
  have mem : E.capping.coreInclusion x ∈ range E.capping.coreInclusion ∩ range (E.capping.cap b) :=
    ⟨⟨x, rfl⟩, ⟨z, eq⟩⟩
  rw [E.capping.core_cap_intersection] at mem
  obtain ⟨p, hp⟩ := mem
  have same := (E.capping.cap_embedding b).isEmbedding.injective
    (eq.trans (hp.symm.trans (attached_eq E b.1 b.2 p).symm))
  have norm : ‖((E.capping.attaching b).symm p).val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using ((E.capping.attaching b).symm p).property
  exact (ne_of_lt hz) ((congrArg (fun w : ClosedCell 3 => ‖w.val‖) same).trans norm)

theorem ends_injective (a : E.tubes.Index) (h : Trivial (M.component (middle E a)).Carrier) :
    Function.Injective (vertex E a) := by
  intro s t eq
  cases s <;> cases t
  · rfl
  · exact (distinct E a h eq).elim
  · exact (distinct E a h eq.symm).elim
  · rfl

variable (a : E.tubes.Index) (single : Single E a) (inj : Function.Injective (vertex E a))

include single inj in
theorem puncture_eq (s : Bool) :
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
    obtain ⟨⟨b, t⟩, z, rfl⟩ := mem_iUnion.mp mem
    have eq : vertex E b t = vertex E a s := (cap_vertex E (b, t) z).symm.trans label
    obtain ⟨p, _, ends⟩ := source_map E
    have same := single b ((ends b t).symm.trans ((congrArg p eq).trans (ends a s)))
    subst b
    have side := inj eq
    subst t
    have hz : ‖z.val‖ = 1 := le_antisymm z.property (not_lt.mp fun lt => out ⟨z, lt, rfl⟩)
    let u : Neck.S2 := ⟨z.val, by simpa only [Metric.mem_sphere, dist_zero_right] using hz⟩
    exact ⟨E.tubes.coreBoundarySphere (a, s) (E.capping.attaching (a, s) u),
      (E.capping.boundary_eq (a, s) u).symm⟩
  · rintro ⟨label, x, rfl⟩
    exact ⟨label, outside E x (a, s)⟩

include single inj in
theorem puncture_compact (s : Bool) : CompactSpace (puncture E a s) := by
  let : CompactSpace E.tubes.core := isCompact_iff_compactSpace.mp E.capping.core_compact
  apply isCompact_iff_compactSpace.mp
  rw [puncture_eq E a single inj]
  exact (isCompact_range E.capping.coreInclusion.continuous).inter_left
    (E.capped.isClosed_componentSet _)

abbrev Pieces := Σ s, ↥(puncture E a s)

-- The disjoint union of the two punctured components embeds back into the core.
include single inj in
theorem restore :
    ∃ r : C(Pieces E a, E.tubes.core), Function.Injective r ∧
      (∀ p, E.capping.coreInclusion (r p) = p.2.val) ∧
      ∀ x : E.tubes.core, ConnectedComponents.mk x.val = middle E a ↔ x ∈ range r := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.tubes.core := E.capping.coreCharts
  have emb := E.capping.core_embedding.isEmbedding
  have mem (p : Pieces E a) : p.2.val ∈ range E.capping.coreInclusion := by
    exact ((Set.ext_iff.mp (puncture_eq E a single inj p.1) p.2.val).mp p.2.property).2
  choose r spec using mem
  have cont : Continuous r := by
    rw [emb.continuous_iff]
    refine continuous_sigma fun s => ?_
    exact continuous_subtype_val.congr (fun y => (spec ⟨s, y⟩).symm)
  refine ⟨⟨r, cont⟩, ?_, spec, ?_⟩
  · rintro ⟨s, x⟩ ⟨t, y⟩ eq
    have same : x.val = y.val := (spec ⟨s, x⟩).symm.trans
      ((congrArg E.capping.coreInclusion eq).trans (spec ⟨t, y⟩))
    have vx : ConnectedComponents.mk x.val = vertex E a s := x.property.1
    have vy : ConnectedComponents.mk y.val = vertex E a t := y.property.1
    have st := inj (vx.symm.trans ((congrArg ConnectedComponents.mk same).trans vy))
    subst t
    exact congrArg (Sigma.mk s) (Subtype.ext same)
  · intro x
    constructor
    · intro hx
      have hit : ConnectedComponents.mk (E.capping.coreInclusion x) ∈ associated E (middle E a) :=
        ⟨x, hx, rfl⟩
      rw [components E a single] at hit
      obtain ⟨s, hs⟩ := hit
      let p : Pieces E a := ⟨s, E.capping.coreInclusion x, hs.symm, outside E x (a, s)⟩
      exact ⟨p, emb.injective (spec p)⟩
    · rintro ⟨p, rfl⟩
      obtain ⟨π, base, ends⟩ := source_map E
      have v : ConnectedComponents.mk p.2.val = vertex E a p.1 := p.2.property.1
      exact (base (r p)).symm.trans ((congrArg π
        ((congrArg ConnectedComponents.mk (spec p)).trans v)).trans (ends a p.1))

end Poincare.OneTube
