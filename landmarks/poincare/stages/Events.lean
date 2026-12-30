import Components

namespace Poincare.Stages
open DifferentialGeometry.Topology Extinction Set
universe u

def AllSimple (M : Stage.{u}) := ∀ C, Simple (M.component C).Carrier

-- Projecting either summand of the presentation restricts to a
-- retraction over the component containing the chosen point.
theorem summand {X Y : Stage.{u}} (x : X.Carrier)
    (i : C(X.Carrier, Y.Carrier)) (r : C(Y.Carrier, X.Carrier))
    (left : Function.LeftInverse r i) (h : AllSimple Y) :
    Simple (X.component (ConnectedComponents.mk x)).Carrier := by
  let C := X.component (ConnectedComponents.mk x)
  let D := Y.component (ConnectedComponents.mk (i x))
  have hi (p : C.Carrier) : i p.val ∈ Y.componentSet (ConnectedComponents.mk (i x)) :=
    congrArg i.continuous.connectedComponentsMap p.property
  have hr (p : D.Carrier) : r p.val ∈ X.componentSet (ConnectedComponents.mk x) := by
    have eq : ConnectedComponents.mk (r p.val) = ConnectedComponents.mk (r (i x)) :=
      congrArg r.continuous.connectedComponentsMap p.property
    exact eq.trans (congrArg ConnectedComponents.mk (left x))
  let f : C(C.Carrier, D.Carrier) := ⟨fun p => ⟨_, hi p⟩,
    (i.continuous.comp continuous_subtype_val).subtype_mk hi⟩
  let g : C(D.Carrier, C.Carrier) := ⟨fun p => ⟨_, hr p⟩,
    (r.continuous.comp continuous_subtype_val).subtype_mk hr⟩
  exact retract f g (fun p => Subtype.ext (left p.val)) (h _)

theorem event {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
    (h : AllSimple M) : AllSimple Q ∧ AllSimple E.discarded := by
  have before : ∀ C, Trivial (M.component C).Carrier := by
    intro C p
    have := (h C).simple
    infer_instance
  have hc : AllSimple E.capped := capped E before
  let e := E.presentation.toHomeomorph
  constructor
  · intro C
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    exact summand (X := Q) (Y := E.capped) x
      ⟨e.symm ∘ Sum.inl, e.symm.continuous.comp continuous_inl⟩
      ⟨Sum.elim id (fun _ => x) ∘ e, (continuous_id.sumElim continuous_const).comp e.continuous⟩
      (fun y => by simp) hc
  · intro C
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    exact summand (X := E.discarded) (Y := E.capped) x
      ⟨e.symm ∘ Sum.inr, e.symm.continuous.comp continuous_inr⟩
      ⟨Sum.elim (fun _ => x) id ∘ e, (continuous_const.sumElim continuous_id).comp e.continuous⟩
      (fun y => by simp) hc

-- No extinction assumption or classification of discarded components.
theorem forward (T : FiniteCutCapTrace.{u})
    (h : ∀ C, Trivial ((T.stage 0).component C).Carrier) :
    (∀ i, AllSimple (T.stage i)) ∧ (∀ i, AllSimple (T.transition i).discarded) := by
  have stages (i) : AllSimple (T.stage i) := by
    induction i using Fin.induction with
    | zero => exact fun C => source (M := T.stage 0) C (h C)
    | succ j ih => exact (event (T.transition j) ih).1
  exact ⟨stages, fun i => (event (T.transition i) (stages i.castSucc)).2⟩

/-- info: 'Poincare.Stages.forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms forward

run_cmd Replay.paths ``forward [`Prune, `Recap, `Bridge, `Walk]

end Poincare.Stages
