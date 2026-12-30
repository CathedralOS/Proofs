import Split
import Count

namespace Poincare.Leaf
open DifferentialGeometry.Topology Extinction Separation OneTube Set
universe u

-- A label on a piece descends to the whole adjunction when its value is
-- constant on the attaching locus. This detects disconnected pieces.
theorem connected_factor {A B X Y : Type*}
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    (i : A → B) (j : A → X) [PreconnectedSpace (AdjunctionSpace i j)]
    (test : C(B ⊕ X, ConnectedComponents Y))
    (agree : ∀ z, test (.inl (i z)) = test (.inr (j z)))
    (full : ∀ y, ∃ u, test u = ConnectedComponents.mk y) (y₀ : Y) : ConnectedSpace Y := by
  let p : AdjunctionSpace i j → ConnectedComponents Y := Quot.lift test (by
    rintro _ _ ⟨z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact agree z
    · exact (agree z).symm)
  have cont : Continuous p := (isQuotientMap_adjunctionMk i j).continuous_iff.mpr test.continuous
  refine connectedSpace_iff_connectedComponent.mpr ⟨y₀, Set.eq_univ_of_forall ?_⟩
  intro y
  obtain ⟨u, hu⟩ := full y
  obtain ⟨v, hv⟩ := full y₀
  exact ConnectedComponents.coe_eq_coe'.mp (hu.symm.trans
    ((congrArg cont.connectedComponentsLift (Subsingleton.elim
      (ConnectedComponents.mk (adjunctionMk i j u)) (ConnectedComponents.mk (adjunctionMk i j v)))).trans hv))

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (a : E.tubes.Index) (s : Bool)

theorem connected_pieces (endpt : Terminal E a s) :
    ConnectedSpace (puncture E a s) ∧ ConnectedSpace (rest E a s) := by
  obtain ⟨e⟩ := split E a s endpt
  have : ConnectedSpace (AdjunctionSpace (inner E a s) (outer E a s)) :=
    e.connectedSpace_iff.mpr inferInstance
  have : SimplyConnectedSpace Neck.S2 := simplyConnectedSpace_sphere_of_two_le (k := 2) (by decide)
  let i := inner E a s
  let j := outer E a s
  have hi : Continuous i := by
    have cont := E.capping.coreInclusion.continuous.comp (E.tubes.coreBoundarySphere (a, s)).continuous
    have c : Continuous (fun z => (i z).val) :=
      cont.congr fun z => (attached_eq E a s z).symm
    exact c.subtype_mk (fun z => (i z).property)
  have hj : Continuous j := (E.tubes.boundarySphere (a, s)).continuous.subtype_mk _
  constructor
  · refine connected_factor i j
      ⟨Sum.elim ConnectedComponents.mk (fun _ => ConnectedComponents.mk (i midpoint.1)),
        ConnectedComponents.continuous_coe.sumElim continuous_const⟩
      ?_ (fun p => ⟨.inl p, rfl⟩) (i midpoint.1)
    exact fun z => congrArg hi.connectedComponentsMap
      (Subsingleton.elim (ConnectedComponents.mk z) (ConnectedComponents.mk midpoint.1))
  · refine connected_factor i j
      ⟨Sum.elim (fun _ => ConnectedComponents.mk (j midpoint.1)) ConnectedComponents.mk,
        continuous_const.sumElim ConnectedComponents.continuous_coe⟩
      ?_ (fun p => ⟨.inr p, rfl⟩) (j midpoint.1)
    exact fun z => congrArg hj.connectedComponentsMap
      (Subsingleton.elim (ConnectedComponents.mk midpoint.1) (ConnectedComponents.mk z))

theorem decompose (h : Trivial (M.component (middle E a)).Carrier) :
    ∃ b t, middle E b = middle E a ∧ vertex E b t ∈ Side E a s ∧ Terminal E b t ∧
      associated E (middle E a) \ {vertex E b t} = Side E b (!t) ∧
      ConnectedSpace (puncture E b t) ∧ ConnectedSpace (rest E b t) ∧
      Nonempty (AdjunctionSpace (inner E b t) (outer E b t) ≃ₜ (M.component (middle E a)).Carrier) := by
  obtain ⟨b, t, hb, term, side⟩ := terminal_on_side E a s fun d hd => bridge E d (hd.symm ▸ h)
  obtain ⟨left, right⟩ := connected_pieces E b t term
  refine ⟨b, t, hb, side, term, ?_, left, right, ?_⟩
  · rw [← hb]
    exact remainder E b (bridge E b (hb.symm ▸ h)) term
  rw [← hb]
  exact split E b t term


/-- info: 'Poincare.Leaf.associated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms associated_iff

/-- info: 'Poincare.Leaf.two_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_leaves

/-- info: 'Poincare.Leaf.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count

/-- info: 'Poincare.Leaf.count_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_all

/-- info: 'Poincare.Leaf.remainder_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms remainder_connected

/-- info: 'Poincare.Leaf.decompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decompose

run_cmd Replay.paths ``decompose [`Terminal, `Removal, `Split, `Joint, `Puncture, `Ends, `Bridge, `Walk]

end Poincare.Leaf
