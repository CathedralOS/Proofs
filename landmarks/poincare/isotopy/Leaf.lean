import Collars

namespace Poincare.Isotopy
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors
open Cylinder Flanks Radial Germ Reparametrize ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

-- The new geometric obligation refers to a quotient of two smooth
-- spheres with their actual ball charts and attaching diffeomorphism.
def Spherical (X : Type u) [TopologicalSpace X] [ChartedSpace Model X] : Prop :=
  Nonempty (X ≃ₘ⟮𝓡 3, 𝓡 3⟯ Poincare.Sphere)

def Binary : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [ChartedSpace Model X] [IsManifold (𝓡 3) ∞ X]
      [T2Space X] [TopologicalSpace Y] [ChartedSpace Model Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
      (c : BallChart 3 (𝓡 3) X) (d : BallChart 3 (𝓡 3) Y)
      (φ : Neck.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Neck.S2),
    let _ := csChartedSpace c d φ.toHomeomorph
    Spherical X → Spherical Y → Spherical (ConnectedSumQuotient c d φ.toHomeomorph)

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

def Round (x : State E) (hx : Prune.Good E x) : Prop :=
  let _ := Patches.atlas E x hx
  Spherical (stage E x)

theorem rejoin (glue : Binary.{u}) (x : State E) (e : End E)
    (hx : Prune.Good E x) (leaf : Active E x e)
    (solution : Solved E x e hx leaf Radial.unit Radial.unit)
    (near : Round E (single E (node E e)) (singleton_good E _))
    (far : Round E (drop E x e) (preserved E x e hx leaf)) : Round E x hx := by
  let _ := Patches.atlas E x hx
  let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
  let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
  let _ := Patches.smooth E (single E (node E e)) (singleton_good E _)
  let _ := Patches.smooth E (drop E x e) (preserved E x e hx leaf)
  obtain ⟨c, d, _, _, D, _, _⟩ := solution
  let _ := csChartedSpace c d (Interiors.turn E e.1 e.2).toHomeomorph
  obtain ⟨s⟩ := glue c d (Interiors.turn E e.1 e.2) near far
  exact ⟨D.symm.trans s⟩

theorem capped (caps : Extinction.Good E.capped) (k : ConnectedComponents E.capped.Carrier)
    (simple : Stages.Simple (E.capped.component k).Carrier) :
    Round E (single E k) (singleton_good E k) := by
  let _ := simple.simple
  let _ := Patches.atlas E (single E k) (singleton_good E k)
  obtain ⟨s⟩ := caps k (fun _ => inferInstance)
  obtain ⟨d, _⟩ := Interiors.terminal E k
  exact ⟨d.symm.trans s⟩

-- Run induction is on the actual edge deletion trace. Carrying the
-- reachability proof lets each induction step use its own smooth quotient.
theorem reconstruct (glue : Binary.{u}) (caps : Extinction.Good E.capped)
    {x : State E} {n : ℕ} (run : Run E x n) :
    ∀ hx : Prune.Good E x, Stages.Simple (stage E x) →
      (∀ y, Relation.ReflTransGen (Stages.Move E) x y →
        ∃ hy : Prune.Good E y, ∀ e (leaf : Active E y e),
          Solved E y e hy leaf Radial.unit Radial.unit) → Round E x hx := by
  induction run with
  | finish x empty k one last =>
    intro hx simple _
    have eq : x = single E k := Prod.ext empty one
    subst x
    exact capped E caps k (Stages.transport last.some simple)
  | step x e n cut tail ih =>
    intro hx simple solutions
    obtain ⟨next, tip⟩ := Stages.step E cut simple
    obtain ⟨_, all⟩ := solutions x .refl
    refine rejoin E glue x e hx cut.active (all e cut.active)
      (capped E caps _ tip) (ih (preserved E x e hx cut.active) next ?_)
    exact fun y path => solutions y (path.head ⟨e, cut, rfl⟩)

theorem component (glue : Binary.{u}) (caps : Extinction.Good E.capped)
    (ready : ReadyToGlue E) (a : E.tubes.Index) :
    Recognized (M.component (middle E a)) := by
  intro h
  let hx := begin_good E a h
  let _ := Patches.atlas E (start E a) hx
  obtain ⟨run, all⟩ := ready a h
  obtain ⟨d, _⟩ := Interiors.initial E a h
  have simple := Stages.transport d.toHomeomorph (Stages.source (M := M) (middle E a) h)
  have round : Round E (start E a) hx := by
    apply reconstruct E glue caps run hx simple
    intro y path
    obtain ⟨_, hy, marks⟩ := all y path
    exact ⟨hy, fun e active => (marks e active).2⟩
  obtain ⟨s⟩ := round
  exact ⟨d.trans s⟩

/-- info: 'Poincare.Isotopy.reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reconstruct

/-- info: 'Poincare.Isotopy.component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms component

end Poincare.Isotopy
