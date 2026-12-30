import Orientation

namespace Poincare.Reparametrize
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder
open Flanks Radial Germ Set Metric
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

attribute [local instance] cellModel cell3 smoothCell3
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (changes : E.tubes.Boundary → Change)

noncomputable def cap (b : E.tubes.Boundary) : C(ClosedCell 3, E.capped.Carrier) :=
  (E.capping.cap b).comp ⟨restrict (changes b), (restrict (changes b)).continuous⟩

theorem range_cap (b : E.tubes.Boundary) :
    range (cap E changes b) = range (E.capping.cap b) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨restrict (changes b) x, rfl⟩
  rintro ⟨x, rfl⟩
  obtain ⟨z, rfl⟩ := (restrict (changes b)).surjective x
  exact ⟨z, rfl⟩

theorem cap_positive (b : E.tubes.Boundary) (x : ClosedCell 3) (hx : (𝓡∂ 3).IsInteriorPoint x) :
    ∃ hi : Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3)
      (Subtype.val : ClosedCell 3 → Space) x),
    ∃ hj : Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (cap E changes b) x),
      Orientation.map (Fin 3)
        ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3)
          (Subtype.val : ClosedCell 3 → Space) x).toLinearMap hi).symm.trans
          (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3) (cap E changes b) x).toLinearMap hj))
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
          (if b.2 then (1 : ℝˣ) else -1) • E.capped.orientation.orientation (cap E changes b x) := by
  let d := changes b
  let y := restrict d x
  let X : Space →L[ℝ] Space :=
    mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : ClosedCell 3 → Space) x
  let Y : Space →L[ℝ] Space :=
    mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : ClosedCell 3 → Space) y
  let A := fderiv ℝ d.φ x.val
  let H : Space →L[ℝ] Space := mfderiv (𝓡∂ 3) (𝓡∂ 3) (restrict d) x
  let J : Space →L[ℝ] Space := mfderiv (𝓡∂ 3) (𝓡 3) (E.capping.cap b) y
  let K : Space →L[ℝ] Space := mfderiv (𝓡∂ 3) (𝓡 3) (cap E changes b) x
  obtain ⟨hi, _⟩ := E.capping.cap_positive b x hx
  obtain ⟨hy, hj, old⟩ := E.capping.cap_positive b y (interior d x hx)
  have ha : Function.Bijective A :=
    DifferentialGeometry.Analysis.bijective_fderiv_of_partialDiffeomorph
      d.φ.toPartialDiffeomorph (mem_univ x.val)
  have hh : Function.Bijective H :=
    ((restrict d).mfderivToContinuousLinearEquiv (by simp) x).bijective
  have factor : K = J.comp H :=
    mfderiv_comp x ((E.capping.cap_embedding b).contMDiff.mdifferentiable (by simp) _)
      ((restrict d).contMDiff.mdifferentiable (by simp) _)
  have hk : Function.Bijective K := by
    rw [factor]
    change Function.Bijective (J ∘ H)
    exact (show Function.Bijective J from hj).comp hh
  refine ⟨hi, hk, ?_⟩
  exact (transport X Y A H J K hi hy ha hh hj hk (square d x)
    (fun u => DFunLike.congr_fun factor u) (positive d x.val) _).trans old

end Poincare.Reparametrize
