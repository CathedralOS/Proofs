
namespace Poincare
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.PiecewiseLinear

theorem planar_of_square (restore : SquareFlow) : Planar :=
  exists_compactly_supported_planar_isotopy restore

theorem from_square (restore : SquareFlow) (traces : Isotopy.Controlled.{0})
    (approximation : PLApproximationManifold.{0} 3) (model : PLSmoothingModelCompact.{0} 3) :
    Problem.Target :=
  from_planar (planar_of_square restore) traces approximation model

/-- info: 'Poincare.planar_of_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms planar_of_square

/-- info: 'Poincare.from_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms from_square

open Lean DifferentialGeometry.Geometry.VectorField in
run_cmd do
  for (src, dst) in [
    (``from_square, ``from_planar), (``from_square, ``planar_of_square),
    (``planar_of_square, ``exists_compactly_supported_planar_isotopy),
    (``exists_compactly_supported_planar_isotopy, ``exists_relative_square_isotopy),
    (``exists_relative_square_isotopy, ``contDiff_pushforward_const),
    (``exists_relative_square_isotopy, ``pushforward_const_ne_zero),
    (``exists_relative_square_isotopy, ``tsupport_pushforward_const_sub_subset),
    (``exists_relative_square_isotopy, ``hasDerivAt_pushforward_const_orbit),
    (``exists_relative_square_isotopy, ``exists_rectangle_deformation_with_smooth_flows),
    (``exists_rectangle_deformation_with_smooth_flows, ``exists_smooth_nonvanishing_homotopy_relative),
    (``exists_rectangle_deformation_with_smooth_flows,
      ``DifferentialGeometry.Analysis.exists_smoothFlow_family_of_uniform_const_off_compact)] do
    let some p := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless p.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} has lost {dst}"

end Poincare
