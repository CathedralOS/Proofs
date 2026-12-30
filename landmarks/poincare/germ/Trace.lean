import Bicollar

namespace Poincare.Germ
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Radial Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (x : State E) (e : End E)

def Solved (hx : Good E x) (leaf : Active E x e) (v w : Speed) : Prop :=
  let _ := Patches.atlas E x hx
  let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
  let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
  ∃ (c : BallChart 3 (𝓡 3) (stage E (single E (node E e))))
    (d : BallChart 3 (𝓡 3) (stage E (drop E x e))),
    let _ := csChartedSpace c d (Interiors.turn E e.1 e.2).toHomeomorph
    Marked E e.1 e.2 (single E (node E e)) (tip E x e) c ∧
    Marked E e.1 (!e.2) (drop E x e) (rest E x e) d ∧
    ∃ D : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₘ⟮𝓡 3, 𝓡 3⟯ stage E x,
      Runs E x e c d v w D.toHomeomorph ∧
      ∀ p, (D (collarMap c d (Interiors.turn E e.1 e.2) p)).val =
        strip E e.1 (axial E e.1 e.2 p)

theorem solve (hx : Good E x) (leaf : Active E x e) (step : Adjusted E x e hx leaf)
    (v w : Speed) (l : SmoothSeam E e.1 e.2 v) (r : SmoothSeam E e.1 (!e.2) w) :
    Solved E x e hx leaf v w := by
  let _ := Patches.atlas E x hx
  let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
  let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
  obtain ⟨c, d, H, left, right, _, formula, all⟩ := step
  let _ := csChartedSpace c d (Interiors.turn E e.1 e.2).toHomeomorph
  obtain ⟨G, runs, center, _, join⟩ := all v w
  obtain ⟨D, h⟩ := join (fits E _ _ v l) (fits E _ _ w r)
  refine ⟨c, d, left, right, D, ?_, ?_⟩
  · rw [show D.toHomeomorph = G from Homeomorph.ext h]
    exact runs
  intro p
  rw [h, center, formula]

theorem along (a : E.tubes.Index) (h : Trivial (M.component (middle E a)).Carrier) :
    Run E (start E a) (localTubes E a).ncard ∧
    ∀ y, Relation.ReflTransGen (Stages.Move E) (start E a) y →
      Ready E y ∧ ∃ hy : Good E y, ∀ e (leaf : Active E y e),
        Prepared E y e hy leaf ∧ ∀ v w : Speed,
          SmoothSeam E e.1 e.2 v → SmoothSeam E e.1 (!e.2) w →
            Solved E y e hy leaf v w := by
  obtain ⟨run, all⟩ := Radial.along E a h
  refine ⟨run, ?_⟩
  intro y path
  obtain ⟨ready, hy, steps⟩ := all y path
  exact ⟨ready, hy, fun e leaf => ⟨(steps e leaf).1, solve E y e hy leaf (steps e leaf).2⟩⟩

/-- info: 'Poincare.Germ.along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms along

run_cmd Replay.paths ``along [`Radial, `Flanks, `Cylinder, `Interiors, `Embedding, `Patches, `Stages, `Prune, `Recap, `Bridge, `Walk, `CutsBase]

/-- info: 'Poincare.Germ.iff_bicollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iff_bicollar

end Poincare.Germ
