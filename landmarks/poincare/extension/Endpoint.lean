
namespace Poincare
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Diffeomorph
open DifferentialGeometry.Topology.PiecewiseLinear

open scoped ContDiff Manifold

-- No planar hypothesis is needed to rule out the naive positive-only argument.
theorem excludes_antipodal (D : ℝ → Binary.Angle)
    (smooth : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × Neck.S2 => D q.1 q.2))
    (start : D 0 = Diffeomorph.refl (𝓡 2) _ ∞) (t : ℝ) :
    D t ≠ sphereAntipodalDiffeomorph (E := Model) (n := 2) := by
  intro antipodal
  let v : Neck.S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h := det_fderiv_sphereRadialExtension_pos_of_isotopy D smooth start t
    (ne_zero_of_mem_unit_sphere v)
  rw [antipodal, sphereRadialExtension_antipodal] at h
  have hd : fderiv ℝ (fun x : Model => -x) (v : Model) =
      -(ContinuousLinearMap.id ℝ Model) := (hasFDerivAt_id (𝕜 := ℝ) (v : Model)).neg.fderiv
  rw [hd] at h
  change 0 < LinearMap.det (-(LinearMap.id : Model →ₗ[ℝ] Model)) at h
  rw [← neg_one_smul ℝ (LinearMap.id : Model →ₗ[ℝ] Model), LinearMap.det_smul] at h
  norm_num [Model] at h

/-- info: 'Poincare.excludes_antipodal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms excludes_antipodal

theorem shell_of_planar (plane : Planar) : Binary.Shell :=
  exists_norm_preserving_diffeomorph_extension_sphere_collar plane

theorem from_planar (plane : Planar) (traces : Isotopy.Controlled.{0})
    (approximation : PLApproximationManifold.{0} 3) (model : PLSmoothingModelCompact.{0} 3) :
    Problem.Target :=
  from_shell (shell_of_planar plane) traces approximation model

/-- info: 'Poincare.shell_of_planar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shell_of_planar

/-- info: 'Poincare.from_planar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms from_planar

open Lean

private def usesPlanar : Expr → Bool
  | .lam _ dom body _ =>
    if dom.isConstOf ``Planar then body.hasLooseBVar 0 else usesPlanar body
  | .mdata _ body => usesPlanar body
  | _ => false

-- The new plane assumption must reach the chart representative by proof
-- applications. Inspect each of the seven modified proof bodies as well.
run_cmd do
  let chain := [``from_planar, ``shell_of_planar,
    ``exists_norm_preserving_diffeomorph_extension_sphere_collar,
    ``exists_norm_preserving_extension_of_positive_radial_derivative,
    ``sphere_isotopy_iff_positive_radial_derivative,
    ``exists_sphere_isotopy_of_positive_chart_derivative,
    ``exists_sphere_isotopy_of_positive_fixed_point_chart,
    ``exists_sphere_isotopy_of_identity_near_point,
    ``exists_isotopy_of_support_in_planar_chart]
  let edges := [( ``from_planar, ``from_shell),
    (``exists_norm_preserving_extension_of_positive_radial_derivative,
      ``Diffeomorph.exists_isotopy_extension_sphere_product_collar),
    (``exists_norm_preserving_diffeomorph_extension_sphere_collar,
      ``sphereRadialExtension_antipodal),
    (``sphere_isotopy_iff_positive_radial_derivative, ``det_radial_pos_iff_det_chart_pos),
    (``exists_sphere_isotopy_of_positive_fixed_point_chart, ``exists_isotopy_realizing_positive_chart_germ),
    (``exists_sphere_isotopy_of_positive_chart_derivative,
      ``DifferentialGeometry.Analysis.exists_compact_isotopy_moving_point),
    (``exists_isotopy_of_support_in_planar_chart, ``exists_compactly_supported_chart_representative),
    (``exists_isotopy_of_support_in_planar_chart, ``exists_diffeomorph_extension_of_chart_family)]
  for (src, dst) in (chain.zip chain.tail) ++ edges do
    let some p := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless usesPlanar p do throwError "Proof of {src} does not use Planar"
    unless p.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} has lost {dst}"

run_cmd Replay.paths ``from_planar [`Charts, `Product, `Shell, `Normalize, `Trace, `Seam, `Leaf, `Collars,
  `Reparametrize, `Transition, `Germ, `Radial, `Flanks, `Cylinder, `Interiors, `Embedding, `Patches,
  `Stages, `Prune, `Recap, `Bridge, `Walk, `Height, `Winding, `CutsBase, `PoincareAtlas,
  `PoincareTransport]

universe u

theorem smooth_of_planar (plane : Planar) (histories : Width.Histories.{u}) : Smooth.{u} :=
  Width.smooth histories (shell_of_planar plane)

/-- info: 'Poincare.smooth_of_planar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms smooth_of_planar

run_cmd Replay.paths ``smooth_of_planar [`WidthEndpoints, `WidthObservation, `WidthControl,
  `WidthBarrier, `EventTimes, `ReceiveEvents, `Charts, `Product, `Shell, `Normalize, `Trace,
  `Seam, `Leaf, `Collars, `Reparametrize, `Transition, `Germ, `Radial, `Flanks,
  `Cylinder, `Interiors, `Embedding, `Patches, `Stages, `Prune, `Recap, `Bridge,
  `Walk, `Height, `Winding, `CutsBase, `PoincareAtlas, `PoincareTransport]

end Poincare
