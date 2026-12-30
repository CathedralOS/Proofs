import Step

namespace Poincare.Stages
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Relation Set
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

def Move (x y : State E) : Prop := ∃ e, Surgery E x e ∧ drop E x e = y

-- Use the saved Omega walk proof with the invariant interpreted as an
-- implication. Every legal prefix preserves both connectivity properties.
theorem follow {x y : State E} (walk : ReflTransGen (Move E) x y) :
    Simple (stage E x) → Simple (stage E y) := by
  refine Transported.path_constant (State E) (Move E)
    (fun u v => Simple (stage E u) → Simple (stage E v)) ?_
    (fun _ _ _ f g h => g (f h)) x y id ?_
  · rintro _ _ ⟨e, q, rfl⟩ h
    exact (step E q h).1
  · intro P first extend
    induction walk with
    | refl => exact first
    | tail _ edge ih => exact extend _ _ edge ih

-- Each removed label is restored by the near cap. The unique label
-- at termination is accounted for by the last homeomorphism.
theorem outputs {x : State E} {n : ℕ} (run : Run E x n) (h : Simple (stage E x)) :
    ∀ K ∈ x.2, Simple (E.capped.component K).Carrier := by
  induction run with
  | finish x empty k one last =>
    intro K hK
    rw [one, mem_singleton_iff] at hK
    subst K
    obtain ⟨f⟩ := last
    exact transport f h
  | step x e n cut tail ih =>
    intro K hK
    obtain ⟨next, leaf⟩ := step E cut h
    by_cases eq : K = node E e
    · exact eq.symm ▸ leaf
    · exact ih next K ⟨hK, eq⟩

theorem source (C : ConnectedComponents M.Carrier) (h : Trivial (M.component C).Carrier) :
    Simple (M.component C).Carrier := by
  let X := (M.component C).Carrier
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Model X
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  refine ⟨inferInstanceAs (LocallyPathConnectedSpace X),
    simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstanceAs (PathConnectedSpace X), ?_⟩⟩
  intro y γ
  rw [← Path.Homotopic.Quotient.eq]
  exact congrArg FundamentalGroup.toPath
    ((h y).elim (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl y))))

theorem all (a : E.tubes.Index) (h : Trivial (M.component (middle E a)).Carrier) :
    Run E (start E a) (localTubes E a).ncard ∧
    (∀ y, ReflTransGen (Move E) (start E a) y → Simple (stage E y)) ∧
    (∀ K ∈ associated E (middle E a), Simple (E.capped.component K).Carrier) := by
  obtain ⟨⟨first⟩, run⟩ := Prune.decompose E a h
  have initial := transport first (source (M := M) (middle E a) h)
  exact ⟨run, fun _ walk => follow E walk initial, outputs E run initial⟩

/-- info: 'Poincare.Stages.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step

/-- info: 'Poincare.Stages.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all

run_cmd Replay.paths ``all [`Prune, `Recap, `Bridge, `Walk]

end Poincare.Stages
