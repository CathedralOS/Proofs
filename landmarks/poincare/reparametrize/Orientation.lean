import Ball

namespace Poincare.Reparametrize
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder
open Flanks Radial Germ Set Metric
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

attribute [local instance] cellModel cell3 smoothCell3

theorem map_trans (L K : Space ≃ₗ[ℝ] Space) (o : Orientation ℝ Space (Fin 3)) :
    Orientation.map (Fin 3) (L.trans K) o =
      Orientation.map (Fin 3) K (Orientation.map (Fin 3) L o) := by
  induction o using Module.Ray.ind with
  | h _ _ => rfl

-- The capping condition compares the derivatives of the cap and of
-- the inclusion into the ambient space at the same interior point.
theorem transport (X Y A H J K : Space →L[ℝ] Space)
    (hx : Function.Bijective X) (hy : Function.Bijective Y)
    (ha : Function.Bijective A) (hh : Function.Bijective H)
    (hj : Function.Bijective J) (hk : Function.Bijective K)
    (square : ∀ u, Y (H u) = A (X u)) (factor : ∀ u, K u = J (H u))
    (sign : 0 < A.toLinearMap.det) (o : Orientation ℝ Space (Fin 3)) :
    Orientation.map (Fin 3) ((LinearEquiv.ofBijective X.toLinearMap hx).symm.trans
      (LinearEquiv.ofBijective K.toLinearMap hk)) o =
    Orientation.map (Fin 3) ((LinearEquiv.ofBijective Y.toLinearMap hy).symm.trans
      (LinearEquiv.ofBijective J.toLinearMap hj)) o := by
  let x := LinearEquiv.ofBijective X.toLinearMap hx
  let y := LinearEquiv.ofBijective Y.toLinearMap hy
  let a := LinearEquiv.ofBijective A.toLinearMap ha
  let h := LinearEquiv.ofBijective H.toLinearMap hh
  let j := LinearEquiv.ofBijective J.toLinearMap hj
  let k := LinearEquiv.ofBijective K.toLinearMap hk
  have eq : x.symm.trans k = a.trans (y.symm.trans j) := by
    ext1 z
    obtain ⟨u, rfl⟩ := x.surjective z
    change k (x.symm (x u)) = j (y.symm (a (x u)))
    rw [x.symm_apply_apply, ← show y (h u) = a (x u) from square u, y.symm_apply_apply]
    exact factor u
  have fixed : Orientation.map (Fin 3) a o = o :=
    (o.map_eq_iff_det_pos a (by simp [Space])).mpr sign
  change Orientation.map (Fin 3) (x.symm.trans k) o = _
  rw [eq, map_trans, fixed]

variable (d : Change)

theorem square (x : ClosedCell 3) :
    ∀ u : Space, mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : ClosedCell 3 → Space) (restrict d x)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) (restrict d) x u) =
    fderiv ℝ d.φ x.val (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : ClosedCell 3 → Space) x u) := by
  let i : ClosedCell 3 → Space := Subtype.val
  have hi : MDifferentiable (𝓡∂ 3) (𝓡 3) i :=
    (Manifold.isSmoothEmbedding_closedCell_inclusion 2).contMDiff.mdifferentiable (by simp)
  have left := mfderiv_comp x (hi (restrict d x))
    ((restrict d).contMDiff.mdifferentiable (by simp) x)
  have right := mfderiv_comp x (d.φ.contMDiff.mdifferentiable (by simp) (i x)) (hi x)
  rw [mfderiv_eq_fderiv] at right
  exact fun u => (DFunLike.congr_fun left u).symm.trans (DFunLike.congr_fun right u)

end Poincare.Reparametrize
