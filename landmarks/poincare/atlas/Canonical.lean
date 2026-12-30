namespace Poincare.Atlas
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
universe u

noncomputable def canonical : Gluing.{u} where
  atlas M N := smoothConnectedSum M N (orientedBallChart M) (orientedBallChart N)
    boundaryAttachment

theorem glue_eq (M N : Label.{u}) :
    canonical.sums.glue M N = connectedSum M N := rfl

theorem total_eq (L : List Label.{u}) : canonical.sums.total L = finiteConnectedSum L := by
  induction L with
  | nil => rfl
  | cons M L ih =>
    cases L with
    | nil => rfl
    | cons N L =>
      change connectedSum M (canonical.sums.total (N :: L)) =
        connectedSum M (finiteConnectedSum (N :: L))
      exact congrArg (connectedSum M) ih

-- The identity cannot serve as the orientation-reversing boundary attachment.
theorem identity_fails :
    ¬ (Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : Model) 1) ∞).preservesOrientation
      (sphereOrientation 2 (by decide)) (sphereOrientation 2 (by decide)).opposite := by
  intro h
  let x : Metric.sphere (0 : Model) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let o := sphereOrientation 2 (by decide)
  exact Module.Ray.ne_neg_self (o.orientation x)
    ((Diffeomorph.preservesOrientation_refl o x).symm.trans (h x))

-- State reconstruction over the release's operation, including empty and singleton lists.
def Reconstruction : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace Model M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [SimplyConnectedSpace M],
    ∃ L : List Label.{u}, (∀ a ∈ L, Standard (forget a)) ∧
      Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ (finiteConnectedSum L).Carrier)

theorem rebuild (h : Reconstruction.{u}) : canonical.{u}.sums.Reconstruction := by
  intro M _ _ _ _ _ _ _
  obtain ⟨L, factors, e⟩ := h M
  refine ⟨L, factors, ?_⟩
  rw [total_eq L]
  exact e

theorem smooth (transport : canonical.{u}.SphereTransport) (unit : canonical.{u}.SphereUnit)
    (h : Reconstruction.{u}) : Smooth.{u} :=
  canonical.smooth transport unit (rebuild h)

#print axioms Transported.frame_scale
#print axioms Transported.seam_sign
#print axioms seam_positive
#print axioms same_orientation_fails
#print axioms identity_fails
#print axioms smoothConnectedSum
#print axioms canonical
#print axioms total_eq
#print axioms smooth

open Lean ConnectedSumQuotient ThreeManifold.ConnectedSum in
run_cmd do
  let shell := ``Geometry.det_fderiv_shellReflect_pos
  let some proof := (← getConstInfo shell).value? (allowOpaque := true)
    | throwError "Missing shell determinant proof"
  let some point := proof.getUsedConstants.find? (fun n =>
      privateToUserName n == `DifferentialGeometry.Geometry.det_fderiv_shellReflectPoint_pos)
    | throwError "Missing pointwise determinant calculation"
  for (src, dst) in [
      (``Transported.seam_sign, ``Transported.frame_scale),
      (``seam_positive, ``Transported.seam_sign), (point, ``seam_positive),
      (``det_fderiv_reflectMap_pos, shell),
      (``det_fderiv_reflectMapInv_pos, ``det_fderiv_reflectMap_pos),
      (``det_reflectDifferential_pos, ``det_fderiv_reflectMapInv_pos),
      (``map_reflectDifferential_stdOrientationModel, ``det_reflectDifferential_pos),
      (``map_reflectDifferential_symm_stdOrientationModel, ``map_reflectDifferential_stdOrientationModel),
      (``rightSmoothOrientation_apply_eq_seamSmoothOrientation, ``map_reflectDifferential_symm_stdOrientationModel),
      (``exists_manifoldOrientation_of_pieces, ``rightSmoothOrientation_apply_eq_seamSmoothOrientation),
      (``exists_manifoldOrientation_of_ballCharts, ``exists_manifoldOrientation_of_pieces),
      (``smoothConnectedSum, ``exists_manifoldOrientation_of_ballCharts),
      (``smoothConnectedSum, ``csIsManifold), (``smoothConnectedSum, ``collarMap_isLocalDiffeomorph'),
      (``smoothConnectedSum, ``interiorLeft_isLocalDiffeomorph'),
      (``smoothConnectedSum, ``interiorRight_isLocalDiffeomorph'),
      (``canonical, ``smoothConnectedSum), (``rebuild, ``total_eq),
      (``smooth, ``canonical), (``smooth, ``Gluing.smooth), (``smooth, ``rebuild)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    if body.getUsedConstantsAsSet.contains dst then continue
    -- Lean lifts individual structure-field proofs into local auxiliary declarations.
    let mut found := false
    if src == ``smoothConnectedSum then
      for aux in body.getUsedConstants do
        if src.isPrefixOf (privateToUserName aux) then
          let some term := (← getConstInfo aux).value? (allowOpaque := true) | continue
          if term.getUsedConstantsAsSet.contains dst then found := true
    unless found do throwError "Proof of {src} no longer uses {dst}"

end Poincare.Atlas

-- FULL RECONSTRUCTION
namespace Poincare
open DifferentialGeometry.Topology.PiecewiseLinear

theorem from_atlas (transport : Atlas.canonical.{0}.SphereTransport)
    (unit : Atlas.canonical.{0}.SphereUnit) (h : Atlas.Reconstruction.{0})
    (approximation : PLApproximationManifold.{0} 3) (model : PLSmoothingModelCompact.{0} 3) :
    Problem.Target :=
  from_gluing Atlas.canonical transport unit (Atlas.rebuild h) approximation model

#print axioms from_atlas

open Lean in
run_cmd do
  let some body := (← getConstInfo ``from_atlas).value? (allowOpaque := true)
    | throwError "Missing atlas proof"
  for dst in [``from_gluing, ``Atlas.canonical, ``Atlas.rebuild] do
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Atlas proof no longer uses {dst}"

end Poincare
