import Enter
import Strip

namespace Poincare.Flanks
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Set
open ConnectedSumQuotient
open scoped Manifold ContDiff
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool)
    {y : State E} [ChartedSpace Model (stage E y)]
    {A : Set (Ambient E)} {c : BallChart 3 (𝓡 3) (stage E y)}

theorem route [IsManifold (𝓡 3) ∞ (stage E y)]
    {T X Y : Type*} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace Model T] [ChartedSpace Model X] [ChartedSpace Model Y]
    {i : c.Punctured → X} (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (i ∘ c.interiorToPunctured))
    {H : X → Y} (f : T → stage E y) (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f)
    (enter : ∀ p, f p ∈ c.interior)
    (reg : ∀ k : T → c.Punctured, (∀ p, (k p).val = f p) →
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (H ∘ i ∘ k))
    (u : c.Punctured) (p : T) (hit : u.val = f p) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ H (i u) := by
  let j : T → c.interior := fun q => ⟨_, enter q⟩
  have hj := Flanks.restrict c.interior j hf
  let k := c.interiorToPunctured ∘ j
  have hk : u = k p := Subtype.ext hit
  rw [hk]
  exact cancel (f := (i ∘ c.interiorToPunctured) ∘ j) (g := H) p
    ((hj p).comp (𝓡 3) _ (hi _)) ((reg k (fun _ => rfl)) p)

end Poincare.Flanks
