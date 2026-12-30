import Output

namespace Poincare.Recap
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Remainder Set
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (a : E.tubes.Index) (s : Bool)
    (term : Terminal E a s)

-- The output is exactly the old output with the leaf component removed.
-- The recut core and all the surviving caps attach in that space.
def Step : Prop :=
  (remaining E a).ncard + 1 = (localTubes E a).ncard ∧
  CompactSpace (Reduced E a s term) ∧ T2Space (Reduced E a s term) ∧
  SimplyConnectedSpace (Reduced E a s term) ∧
  (∀ b, Topology.IsEmbedding (tube E a s term b)) ∧
  (Pairwise fun b d => Disjoint (range (tube E a s term b)) (range (tube E a s term d))) ∧
  (∀ b, Disjoint (range (tube E a s term b)) (range (disk E a s term))) ∧
  ∃ f : C(cut E a s term, E.capped.Carrier), Topology.IsClosedEmbedding f ∧
    range f ∪ caps E a = output E a s ∧
    (∀ z, f (plug E a s term z) = E.capping.cap (a, !s) z) ∧
    (∀ b t p, f (endPoint E a s term b t (E.capping.attaching (b.val, t) p)) =
      E.capping.cap (b.val, t) (sphereToClosedCell p)) ∧
    (∀ b t, range f ∩ range (E.capping.cap (b.val, t)) = range (f ∘ endPoint E a s term b t))

theorem step (h : Trivial (M.component (middle E a)).Carrier) : Step E a s term := by
  obtain ⟨f, emb, copy_eq, plug_eq, image⟩ := identifies E a s term
  refine ⟨decreases E a, reduced_compact E a s term, reduced_t2 E a s term,
    reduced_simple E a s term h, tube_embedding E a s term, tubes_disjoint E a s term,
    tube_disk E a s term, f, emb, ?_, plug_eq, ?_, ?_⟩
  · rw [image, exhaust E a s term]
  · intro b t p
    unfold endPoint
    rw [copy_eq, E.capping.boundary_eq]
    rfl
  · intro b t
    have eq (p) : (f ∘ endPoint E a s term b t) p =
        (E.capping.coreInclusion.comp (E.tubes.coreBoundarySphere (b.val, t))) p := by
      unfold endPoint
      rw [Function.comp_apply, copy_eq]
      rfl
    rw [funext eq, ← E.capping.core_cap_intersection]
    ext y
    constructor
    · rintro ⟨hy, hit⟩
      rw [image] at hy
      rcases hy with ⟨x, rfl⟩ | conflict
      · exact ⟨⟨⟨x.val.val, x.property⟩, rfl⟩, hit⟩
      · exact (Set.disjoint_left.mp (E.capping.cap_disjoint
          (show (b.val, t) ≠ (a, !s) from fun e => b.property.2 (congrArg Prod.fst e)))
          hit conflict).elim
    · intro hy
      have hit := hy.2
      rw [E.capping.core_cap_intersection] at hy
      obtain ⟨p, rfl⟩ := hy
      exact ⟨⟨endPoint E a s term b t p, eq p⟩, hit⟩

theorem reduce (h : Trivial (M.component (middle E a)).Carrier) :
    ∃ b t, middle E b = middle E a ∧ vertex E b t ∈ Side E a s ∧
      (remaining E b).ncard + 1 = (localTubes E a).ncard ∧
      ∃ leaf : Terminal E b t, Step E b t leaf := by
  obtain ⟨b, t, hb, leaf, side⟩ :=
    terminal_on_side E a s fun d hd => bridge E d (hd.symm ▸ h)
  have tubes : localTubes E b = localTubes E a := by unfold localTubes; rw [hb]
  exact ⟨b, t, hb, side, (decreases E b).trans (congrArg Set.ncard tubes),
    leaf, step E b t leaf (hb.symm ▸ h)⟩

/-- info: 'Poincare.Recap.Filling.simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Filling.simple

/-- info: 'Poincare.Recap.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step

/-- info: 'Poincare.Recap.reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reduce

run_cmd Replay.paths ``reduce [`Remainder, `Bridge, `Walk]

end Poincare.Recap
