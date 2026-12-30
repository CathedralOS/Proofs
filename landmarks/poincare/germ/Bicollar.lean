import Rank

namespace Poincare.Germ
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Radial Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (v : Speed)

theorem seam_local (seam : SmoothSeam E a s v) (p : Neck.S2) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (paste E a s v) (p, Radial.zero) := by
  let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] Model :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (paste E a s v) (p, Radial.zero)
  let A := (D.toLinearMap.linearEquivOfInjective (seam_injective E a s v seam p)
    (by simp [Module.finrank_prod])).toContinuousLinearEquiv
  have h := smooth E a s v seam
  exact Manifold.isLocalDiffeomorphAt_of_hasMFDerivAt_equiv _ h (p, Radial.zero) A
    ((h.mdifferentiable (by simp) _).hasMFDerivAt)

theorem iff_bicollar : SmoothSeam E a s v ↔ Bicollar E a s v := by
  constructor
  · exact fun seam p => ⟨_, seam_local E a s v seam p, .of_forall (sides E a s v)⟩
  intro join p
  obtain ⟨C, h, eq⟩ := join p
  apply h.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [eq] with q matchq
  rcases le_total 0 q.2.val with hq | hq
  · obtain ⟨b, e, original⟩ := matchq.1 hq
    rw [at_core E a s v q hq, e]
    exact congrArg E.capping.coreInclusion
      (Subtype.ext ((on_core E a s v q hq).trans original))
  obtain ⟨r, hr, e⟩ := matchq.2 hq
  rw [at_cap E a s v q hq, e]
  exact congrArg (fun z : Shell => E.capping.cap (a, s) (ray z))
    (Prod.ext rfl (Subtype.ext ((on_cap q hq).trans hr.symm)))

theorem fits (seam : SmoothSeam E a s v) : FitsAtSpeed E a s v :=
  fits_of_bicollar E a s v ((iff_bicollar E a s v).mp seam)

end Poincare.Germ
