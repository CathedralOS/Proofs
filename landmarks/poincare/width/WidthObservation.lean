import WidthControl
import Trace

namespace Poincare.Width
open DifferentialGeometry.Topology Extinction
open scoped Manifold ContDiff
universe u

/-- The event times and completed cut/cap transitions at a finite horizon.
    Zero events are allowed. The last event can precede the horizon. -/
structure Observation (H : ℝ) where
  eventCount : ℕ
  time : Fin (eventCount + 1) → ℝ
  time_zero : time 0 = 0
  time_strictMono : StrictMono time
  time_le_horizon : time (Fin.last eventCount) ≤ H
  stage : Fin (eventCount + 1) → Stage.{u}
  transition : (i : Fin eventCount) → SphericalCutCapTransition (stage i.castSucc) (stage i.succ)
  controlled : ∀ i, (transition i).poincareControlled

namespace Observation

variable {H c A : ℝ} (T : Observation.{u} H)

def eventTimes : Set ℝ := Set.range (fun i : Fin T.eventCount => T.time i.succ)

abbrev terminal := (T.stage (Fin.last T.eventCount)).Carrier

theorem bounded (i : Fin (T.eventCount + 1)) : T.time i ≤ H :=
  (T.time_strictMono.monotone (Fin.le_last i)).trans T.time_le_horizon

/-- The geometric input for each surviving component has exactly the
    value, scalar hypotheses and initial bound of ObservedComparisonRecord. -/
def Records (c A : ℝ) : Prop :=
  ∀ _ : ConnectedComponents T.terminal, ∃ W,
    ScalarComparisonHypotheses c H T.eventTimes W ∧ W 0 ≤ A

theorem extinct (compare : T.Records c A) (late : extinctionThreshold c A < H) :
    IsEmpty T.terminal := by
  refine ⟨fun x => ?_⟩
  obtain ⟨W, law, bound⟩ := compare (ConnectedComponents.mk x)
  exact late.not_ge (horizon T.time T.time_zero T.time_strictMono T.bounded law bound)

theorem positive (initial : Nonempty (T.stage 0).Carrier) (empty : IsEmpty T.terminal) :
    0 < T.eventCount := by
  by_contra! h
  have eq : (0 : Fin (T.eventCount + 1)) = Fin.last T.eventCount :=
    Fin.ext (by simp; omega)
  rw [eq] at initial
  exact empty.false initial.some

end Observation

/-- It suffices to observe each positive integer horizon independently.
    The two constants are fixed before the horizon is chosen. -/
def Histories : Prop :=
  ∀ (M : Stage.{u}) [SimplyConnectedSpace M.Carrier],
    ∃ c A : ℝ, ∀ n : ℕ, 0 < n →
      ∃ T : Observation.{u} n,
        Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (T.stage 0).Carrier) ∧ T.Records c A

theorem controlled (histories : Histories.{u}) : Isotopy.Controlled.{u} := by
  intro N _ _ _ _ _ _ _
  obtain ⟨o⟩ := Manifold.exists_manifoldOrientation_of_simply_connected
    (E := Model) (M := N) (n := 3) (by simp [Model])
  let M : Stage.{u} := { Carrier := N, orientation := o }
  let _ : SimplyConnectedSpace M.Carrier := inferInstanceAs (SimplyConnectedSpace N)
  obtain ⟨c, A, observe⟩ := histories M
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (extinctionThreshold c A))
  obtain ⟨positive, late⟩ := max_lt_iff.mp hn
  obtain ⟨T, ⟨e⟩, records⟩ := observe n (by exact_mod_cast positive)
  have empty := T.extinct records late
  have pos := T.positive ⟨e (Classical.arbitrary N)⟩ empty
  exact ⟨⟨T.eventCount, pos, T.stage, T.transition⟩, ⟨e⟩, T.controlled, empty⟩

/-- info: 'Poincare.Width.controlled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms controlled

open Lean in
run_cmd do
  for (src, dst) in [
      (``controlled, ``Manifold.exists_manifoldOrientation_of_simply_connected),
      (``controlled, ``Observation.positive), (``controlled, ``Observation.extinct),
      (``Observation.extinct, ``horizon), (``horizon, ``propagate), (``horizon, ``slab),
      (``horizon, ``terminal_iff), (``slab, ``derivative), (``slab, ``incoming)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"

end Poincare.Width
