import Stages
import Cap

namespace Poincare.Patches
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

noncomputable local instance readyCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2

def Ready (x : State E) : Prop :=
  ∃ hx : Good E x,
    (let _ := atlas E x hx
     IsManifold (𝓡 3) ∞ (stage E x)) ∧ Stages.Simple (stage E x) ∧
    ∀ e (leaf : Active E x e),
      let _ := atlas E (drop E x e) (preserved E x e hx leaf)
      ∃ g : ClosedCell 3 → stage E (drop E x e),
        ContMDiff (𝓡∂ 3) (𝓡 3) ∞ g ∧ Topology.IsEmbedding g ∧
        ∀ z, (g z).val = ball E e.1 (!e.2) z

theorem prepared (a : E.tubes.Index) (h : Trivial (M.component (middle E a)).Carrier) :
    Run E (start E a) (localTubes E a).ncard ∧
    ∀ y, Relation.ReflTransGen (Stages.Move E) (start E a) y → Ready E y := by
  obtain ⟨run, simple, _⟩ := Stages.all E a h
  refine ⟨run, ?_⟩
  intro y path
  have good : Good E y := by
    induction path with
    | refl => exact begin_good E a h
    | tail _ cut ih =>
      obtain ⟨e, surgery, rfl⟩ := cut
      exact preserved E _ _ ih surgery.active
  exact ⟨good, smooth E y good, simple y path, fun e leaf => recap E y e good leaf⟩

/-- info: 'Poincare.Patches.prepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prepared

run_cmd Replay.paths ``prepared [`Stages, `Prune, `Recap, `Bridge, `Walk]

end Poincare.Patches
