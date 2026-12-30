
namespace Poincare
open DifferentialGeometry.Analysis DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.PiecewiseLinear

theorem square_of_escape (escape : Escape) : SquareFlow :=
  exists_relative_isotopy_of_square_flow escape

theorem from_escape (escape : Escape) (traces : Isotopy.Controlled.{0})
    (approximation : PLApproximationManifold.{0} 3) (model : PLSmoothingModelCompact.{0} 3) :
    Problem.Target :=
  from_square (square_of_escape escape) traces approximation model

theorem from_vertical (remaining : VerticalEscape) (traces : Isotopy.Controlled.{0})
    (approximation : PLApproximationManifold.{0} 3) (model : PLSmoothingModelCompact.{0} 3) :
    Problem.Target :=
  from_escape (escape_of_vertical remaining) traces approximation model

/-- info: 'Poincare.square_of_escape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms square_of_escape

/-- info: 'Poincare.from_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms from_vertical

open Lean

private def usesEscape : Expr → Bool
  | .lam _ dom body _ =>
    if dom.isConstOf ``Escape then body.hasLooseBVar 0 else usesEscape body
  | .mdata _ body => usesEscape body
  | _ => false

run_cmd do
  let chain := [``from_escape, ``square_of_escape, ``exists_relative_isotopy_of_square_flow,
    ``exists_boundary_fixed_square_reconstruction, ``exists_smooth_inverse_rightEdgeExitMap,
    ``exists_smooth_inverse_leftEdgeSquareMap, ``exists_smooth_leftEdge_coordinates,
    ``exists_leftEdge_flow_coordinates, ``exists_neg_leftEdge_crossing, ``exists_pos_rightEdge_crossing]
  let branches := [
    (``from_escape, ``from_square),
    (``exists_relative_isotopy_of_square_flow, ``exists_diffeomorph_extension_of_rectangle_family),
    (``exists_relative_isotopy_of_square_flow, ``exists_smooth_square_exitTime),
    (``exists_smooth_square_exitTime, ``exists_pos_rightEdge_crossing),
    (``exists_smooth_inverse_leftEdgeSquareMap, ``mem_square_iff_time_mem_Icc),
    (``mem_square_iff_time_mem_Icc, ``exists_leftEdge_flow_coordinates),
    (``exists_boundary_fixed_square_reconstruction, ``exists_reparametrization_with_uniform_square_strips),
    (``exists_pos_rightEdge_crossing, ``le_of_integralCurve_constant_incoming_halfSpace)]
  for (src, dst) in (chain.zip chain.tail) ++ branches do
    let some proof := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless usesEscape proof do throwError "{src} does not use its escape hypothesis"
    unless proof.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"
  for (src, dst) in [(``from_vertical, ``from_escape), (``from_vertical, ``escape_of_vertical),
      (``escape_of_vertical, ``forward_exit)] do
    let some proof := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless proof.getUsedConstantsAsSet.contains dst do throwError "{src} has lost {dst}"

run_cmd Replay.paths ``from_vertical [`Core, `Crossing, `Boxes, `Fields, `Extension, `Product, `Charts,
  `Binary, `Shell, `Normalize, `Trace, `Seam, `Leaf, `Collars, `Reparametrize, `Transition, `Germ, `Radial, `Flanks,
  `Cylinder, `Interiors, `Embedding, `Patches, `Stages, `Prune, `Recap, `Bridge, `Walk, `Height, `Winding,
  `CutsBase, `PoincareAtlas, `PoincareTransport]

end Poincare
