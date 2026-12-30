import Trace

namespace Poincare.Stages
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Set
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

-- A component missed by surgery lies entirely in the core, and no cap
-- can occur over it. Both of its copies have the same ambient image.
theorem uncut (C : ConnectedComponents M.Carrier) (miss : ¬ Hit E C)
    (h : Trivial (M.component C).Carrier) (K) (hk : K ∈ associated E C) :
    Simple (E.capped.component K).Carrier := by
  have none : ∀ b, middle E b ≠ C := fun b e => miss ((hit_iff E C).mpr ⟨b, e⟩)
  have only : associated E C = {K} := by
    have card := count_all E C h
    have empty : {b : E.tubes.Index | middle E b = C} = ∅ :=
      Set.eq_empty_of_forall_notMem fun b => none b
    rw [empty, ncard_empty, zero_add] at card
    obtain ⟨k, eq⟩ := Set.ncard_eq_one.mp card
    rw [eq, mem_singleton_iff] at hk
    exact hk.symm ▸ eq
  obtain ⟨π, base, ends⟩ := source_map E
  obtain ⟨u, hu, link⟩ := hk
  have key : π K = C := (congrArg π link.symm).trans ((base u).trans hu)
  have same : src E '' M.componentSet C = dst E '' E.capped.componentSet K := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have core : x ∈ E.tubes.core := by
        intro gone
        obtain ⟨a, ha⟩ := mem_iUnion.mp gone
        exact miss ⟨a, x, ha, hx⟩
      let y : E.tubes.core := ⟨x, core⟩
      have mem : ConnectedComponents.mk (E.capping.coreInclusion y) ∈ associated E C := ⟨y, hx, rfl⟩
      rw [only, mem_singleton_iff] at mem
      exact ⟨_, mem, (common E y).symm⟩
    · rintro ⟨y, hy, rfl⟩
      have origin : π (ConnectedComponents.mk y) = C := (congrArg π hy).trans key
      have cover : y ∈ range E.capping.coreInclusion ∪ ⋃ b, range (E.capping.cap b) := by
        rw [E.capping.exhaustive]
        trivial
      rcases cover with ⟨x, rfl⟩ | caps
      · exact ⟨x.val, (base x).symm.trans origin, common E x⟩
      obtain ⟨⟨b, t⟩, v, rfl⟩ := mem_iUnion.mp caps
      exact (none b ((ends b t).symm.trans
        ((congrArg π (cap_vertex E (b, t) v).symm).trans origin))).elim
  have hs := transport ((src_emb E).homeomorphImage (M.componentSet C)) (source (M := M) C h)
  rw [same] at hs
  exact transport ((dst_emb E).homeomorphImage _).symm hs

theorem component (C : ConnectedComponents M.Carrier) (h : Trivial (M.component C).Carrier) :
    ∀ K ∈ associated E C, Simple (E.capped.component K).Carrier := by
  by_cases hit : Hit E C
  · obtain ⟨a, rfl⟩ := (hit_iff E C).mp hit
    exact (all E a h).2.2
  exact uncut E C hit h

-- Include every capped component, before any of them are discarded.
theorem capped (h : ∀ C, Trivial (M.component C).Carrier) (K) :
    Simple (E.capped.component K).Carrier := by
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe K
  have cover : y ∈ range E.capping.coreInclusion ∪ ⋃ b, range (E.capping.cap b) := by
    rw [E.capping.exhaustive]
    trivial
  rcases cover with ⟨x, rfl⟩ | caps
  · exact component E _ (h (ConnectedComponents.mk x.val)) _ ⟨x, rfl, rfl⟩
  obtain ⟨⟨a, s⟩, z, rfl⟩ := mem_iUnion.mp caps
  rw [cap_vertex]
  exact component E _ (h _) _ (vertex_mem E a s)

/-- info: 'Poincare.Stages.capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms capped

run_cmd Replay.paths ``capped [`Prune, `Recap, `Bridge, `Walk]

end Poincare.Stages
