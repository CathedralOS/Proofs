import Bridge

namespace Poincare.Separation
open DifferentialGeometry.Topology Extinction
open scoped Manifold ContDiff
universe u

theorem backward {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
    (split : ForestStep E) (ctrl : E.poincareControlled) (next : Good Q) : Good M := by
  intro C trivial
  obtain ⟨caps, handles, product, ⟨d⟩⟩ := split_trivial E split C trivial
  refine recognize_sum _ _ d ?_ trivial
  intro a ha
  rcases List.mem_append.mp ha with hcap | hhandle
  · obtain ⟨K, _, rfl⟩ := List.mem_map.mp hcap
    rcases cap_component E K with ⟨k, ⟨e⟩⟩ | ⟨k, ⟨e⟩⟩
    · exact transfer (F := E.capped.component K) (G := Q.component k) e (next k)
    · exact transfer (F := E.capped.component K) (G := E.discarded.component k) e
        (discarded _ (ctrl k))
  · exact fun t => (no_handle (carry (product a hhandle).some t)).elim

def ForestHistories : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace Model M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [SimplyConnectedSpace M],
    ∃ T : FiniteCutCapTrace.{u}, Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ (T.stage 0).Carrier) ∧
      T.poincareControlled ∧ T.extinct ∧ ∀ i, ForestStep (T.transition i)

theorem smooth (histories : ForestHistories.{u}) : Smooth.{u} := by
  intro M _ _ _ _ _ _ _
  obtain ⟨T, ⟨e⟩, ctrl, empty, split⟩ := histories M
  have stages : ∀ i, Good (T.stage i) := by
    refine Fin.reverseInduction (motive := fun i => Good (T.stage i)) ?_ ?_
    · intro C
      exact (ConnectedComponents.isEmpty_iff_isEmpty.mpr empty).elim C
    · exact fun i ih => Separation.backward (T.transition i) (split i) (ctrl i) ih
  let : ConnectedSpace (T.stage 0).Carrier := e.toHomeomorph.connectedSpace_iff.mp inferInstance
  let C := ConnectedComponents.mk (e (Classical.arbitrary M))
  let d := e.trans ((T.stage 0).componentDiffeomorph C)
  obtain ⟨s⟩ := stages 0 C (carry d.toHomeomorph (fun _ => inferInstance))
  exact ⟨d.trans s⟩

end Poincare.Separation

namespace Poincare
open DifferentialGeometry.Topology.PiecewiseLinear

theorem from_forest : Separation.ForestHistories.{0} → PLApproximationManifold.{0} 3 →
    PLSmoothingModelCompact.{0} 3 → Problem.Target :=
  fun h a m => from_PLManifold a m (Separation.smooth h)

/-- info: 'Poincare.from_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms from_forest
run_cmd Replay.paths ``from_forest [`Walk, `Bridge, `Height, `Winding, `CutsBase, `PoincareAtlas, `PoincareTransport]

end Poincare
