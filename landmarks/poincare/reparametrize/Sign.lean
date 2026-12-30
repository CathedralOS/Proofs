import Derivatives

namespace Poincare.Reparametrize
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder
open Flanks Radial Germ Set Metric
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

abbrev Space := EuclideanSpace ℝ (Fin 3)

structure Change where
  φ : Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space
  fixed : EqOn φ id (Metric.sphere 0 1)
  ball : φ '' closedBall 0 1 = closedBall 0 1

variable (d : Change)

theorem outside (x : Space) (hx : x ∈ (Metric.ball (0 : Space) 1)ᶜ) :
    d.φ x ∈ (Metric.ball (0 : Space) 1)ᶜ := by
  intro inside
  have h : d.φ x ∈ d.φ '' closedBall 0 1 := by
    rw [d.ball]
    exact ball_subset_closedBall inside
  obtain ⟨y, hy, eq⟩ := h
  have boundary : x ∈ Metric.sphere (0 : Space) 1 := by
    rw [d.φ.injective eq] at hy
    exact le_antisymm (mem_closedBall.mp hy) (not_lt.mp hx)
  rw [d.fixed boundary] at inside
  exact hx inside

-- The differential at a rim point can be joined to the identity
-- without crossing the singular locus, even if it shears the normal.
theorem rim_sign (p : Space) (hp : p ∈ Metric.sphere (0 : Space) 1) :
    0 < (fderiv ℝ d.φ p).toLinearMap.det := by
  let D := (d.φ.toPartialDiffeomorph)
  have pos := D.inner_fderiv_pos_of_mapsTo_compl_ball zero_lt_one hp (mem_univ _)
    d.fixed (fun x h => outside d x h.1)
  let A := fun t : ℝ => (1 - t) • ContinuousLinearMap.id ℝ Space + t • fderiv ℝ d.φ p
  have nz (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) : (A t).toLinearMap.det ≠ 0 := by
    have inj : Function.Injective (A t) :=
      Diffeomorph.injective_convex_combination_fderiv_of_eqOn_sphere zero_lt_one hp
        (d.φ.contMDiff.contDiff.differentiable (by simp) _) d.fixed pos h
    exact ((A t).toLinearMap.linearEquivOfInjective inj rfl).isUnit_det'.ne_zero
  have c : Continuous (fun t => (A t).toLinearMap.det) := by
    apply ContinuousLinearMap.continuous_det.comp
    unfold A
    fun_prop
  have sign : 0 < (A 1).toLinearMap.det := by
    by_contra! bad
    obtain ⟨t, ht, he⟩ := isPreconnected_Icc.intermediate_value
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
      c.continuousOn (show (0 : ℝ) ∈ Icc (A 1).toLinearMap.det (A 0).toLinearMap.det from
        ⟨bad, by simp [A]⟩)
    exact nz t ht he
  simpa [A] using sign

theorem positive (x : Space) : 0 < (fderiv ℝ d.φ x).toLinearMap.det := by
  let p := Classical.arbitrary Neck.S2
  exact (DifferentialGeometry.Analysis.det_fderiv_pos_iff_of_preconnected d.φ.toPartialDiffeomorph
    isPreconnected_univ (mem_univ p.val) (mem_univ x)).mp (rim_sign d p.val p.property)

end Poincare.Reparametrize
