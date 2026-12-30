import Ball
import Compare

namespace Poincare.Embedding
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Set
open scoped Manifold ContDiff Topology
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (x : State E)

noncomputable local instance closedBall : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2

def Next (hx : Good E x) (e : End E) (leaf : Active E x e) : Prop :=
  let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
  (∃ g : ClosedCell 3 → stage E (drop E x e),
      Manifold.IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ g ∧
      ∀ z, (g z).val = ball E e.1 (!e.2) z)

theorem along (a : E.tubes.Index) (h : Trivial (M.component (middle E a)).Carrier) :
    Run E (start E a) (localTubes E a).ncard ∧
    ∀ y, Relation.ReflTransGen (Stages.Move E) (start E a) y →
      Ready E y ∧ ∃ hy : Good E y, ∀ e (leaf : Active E y e), Next E y hy e leaf := by
  obtain ⟨run, all⟩ := Patches.prepared E a h
  refine ⟨run, fun y path => ⟨all y path, ?_⟩⟩
  obtain ⟨hy, _⟩ := all y path
  exact ⟨hy, fun e leaf => replacement E y e hy leaf⟩

/-- info: 'Poincare.Embedding.along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms along

run_cmd Replay.paths ``along [`Patches, `Stages, `Prune, `Recap, `Bridge, `Walk]

end Poincare.Embedding
