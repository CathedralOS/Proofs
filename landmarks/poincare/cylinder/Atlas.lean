import Seam

namespace Poincare.Cylinder
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

open ConnectedSumQuotient

-- Pass from smoothness in the collar parametrization to a statement
-- on the actual quotient atlas, using local inverses on the source.
theorem transfer {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace Model X] [ChartedSpace Model Y]
    {f : CollarDomain → X} {g : X → Y} (p : CollarDomain)
    (hf : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ f p)
    (hg : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (g ∘ f) p) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g (f p) := by
  obtain ⟨k, hk, h⟩ := hf
  obtain ⟨l, hl, j⟩ := hg
  refine ⟨k.symm.trans l, ?_, ?_⟩
  · rw [h hk]
    exact ⟨k.toPartialEquiv.map_source hk,
      show k.symm (k p) ∈ l.source from (k.toPartialEquiv.left_inv hk).symm ▸ hl⟩
  intro q hq
  have eq : f (k.symm q) = q :=
    (h (k.toPartialEquiv.map_target hq.1)).trans (k.toPartialEquiv.right_inv hq.1)
  exact (congrArg g eq).symm.trans (j hq.2)

variable (x : State E) (e : End E)
    [ChartedSpace Model (stage E (single E (node E e)))]
    [ChartedSpace Model (stage E (drop E x e))]
    (c : BallChart 3 (𝓡 3) (stage E (single E (node E e))))
    (d : BallChart 3 (𝓡 3) (stage E (drop E x e)))
    (H : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₜ stage E x)

def SmoothCollar (hx : Good E x) : Prop :=
  let _ := Patches.atlas E x hx
  let _ := csChartedSpace c d (Interiors.turn E e.1 e.2).toHomeomorph
  ∀ z ∈ range (collarMap c d (Interiors.turn E e.1 e.2)),
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ H z

theorem seam [IsManifold (𝓡 3) ∞ (stage E (single E (node E e)))]
    [IsManifold (𝓡 3) ∞ (stage E (drop E x e))]
    (left : Calibrated E e.1 e.2 (single E (node E e)) c)
    (right : Calibrated E e.1 (!e.2) (drop E x e) d)
    (model : Realizes E x e c d H) (hx : Good E x) (leaf : Active E x e) :
    SmoothCollar E x e c d H hx := by
  let _ := Patches.atlas E x hx
  let _ := csChartedSpace c d (Interiors.turn E e.1 e.2).toHomeomorph
  unfold SmoothCollar
  rintro _ _ _ ⟨p, rfl⟩
  exact transfer (g := H) p
    (ThreeManifold.ConnectedSum.collarMap_isLocalDiffeomorph' c d (Interiors.turn E e.1 e.2) p)
    (regular E x e c d H left right model hx leaf p)

/-- info: 'Poincare.Cylinder.seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms seam

end Poincare.Cylinder
