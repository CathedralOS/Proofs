import Height
import Walk

namespace Poincare.Separation
open DifferentialGeometry.Topology Extinction
open scoped Real
universe u

theorem constant_on_walk {V : Type u} (edge : V → V → Prop) (H : V → ℝ)
    (keep : ∀ x y, edge x y → H x = H y) (x y : V)
    (walk : Relation.ReflTransGen edge x y) : H x = H y := by
  refine Transported.path_constant V edge (fun a b => H a = H b) keep
    (fun _ _ _ => Eq.trans) x y rfl ?_
  intro P start step
  induction walk with
  | refl => exact start
  | tail _ e ih => exact step _ _ e ih

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

-- Keep the tube indices. A different tube with the same endpoints gives a valid detour.
def OtherEdge (a : E.tubes.Index) (x y : ConnectedComponents E.capped.Carrier) : Prop :=
  ∃ b, b ≠ a ∧ ∃ s : Bool, x = vertex E b s ∧ y = vertex E b (!s)

def Bridge (a : E.tubes.Index) : Prop :=
  ¬ Relation.ReflTransGen (OtherEdge E a) (vertex E a false) (vertex E a true)

theorem bridge (a : E.tubes.Index) (h : Trivial (M.component (middle E a)).Carrier) :
    Bridge E a := by
  obtain ⟨H, low, high, keep⟩ := height E a h
  have step : ∀ x y, OtherEdge E a x y → H x = H y := by
    rintro _ _ ⟨b, ne, s, rfl, rfl⟩
    cases s
    · exact keep b ne
    · exact (keep b ne).symm
  intro path
  have eq := constant_on_walk _ H step _ _ path
  rw [low, high] at eq
  exact (by positivity : 0 < 2 * π).ne eq

theorem distinct (a : E.tubes.Index) (h : Trivial (M.component (middle E a)).Carrier) :
    vertex E a false ≠ vertex E a true := by
  intro eq
  apply bridge E a h
  rw [eq]

-- No split is required on a source component containing a cycle.
def ForestStep : Prop :=
  ∀ C, Hit E C → (∀ a, middle E a = C → Bridge E a) → Split E C

theorem forest_of_tubes (t : TubeStep E) : ForestStep E := by
  intro C hit _
  obtain ⟨a, rfl⟩ := (hit_iff E C).mp hit
  exact t a

theorem split_trivial (split : ForestStep E) (C : ConnectedComponents M.Carrier)
    (h : Trivial (M.component C).Carrier) : Split E C := by
  by_cases hit : Hit E C
  · exact split C hit fun a e => bridge E a (e.symm ▸ h)
  · obtain ⟨K, d⟩ := uncut_component E C hit
    exact ⟨[K], [], by simp, d⟩

/-- info: 'Transported.path_constant' does not depend on any axioms -/
#guard_msgs in
#print axioms Transported.path_constant
/-- info: 'Poincare.Separation.bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bridge
/-- info: 'Poincare.Separation.split_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms split_trivial

end Poincare.Separation
