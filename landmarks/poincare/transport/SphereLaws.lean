namespace Poincare.Transport
open DifferentialGeometry.Topology
universe u

-- A diffeomorphism to S³ may reverse orientation. Repair each factor separately.
theorem transport : Atlas.canonical.{u}.SphereTransport := by
  intro M N hM hN
  exact connectedSum_unorientedTransport_holds M standardThreeSphereLift N standardThreeSphereLift
    (nonempty_orientedDiffeomorph_standardThreeSphere_of_diffeomorph M hM)
    (nonempty_orientedDiffeomorph_standardThreeSphere_of_diffeomorph N hN)

-- Only the right unit on the particular pair (S³, S³) is needed.
theorem unit : Atlas.canonical.{u}.SphereUnit :=
  nonempty_diffeomorph_connectedSum_sphere_right_unit standardThreeSphereLift

theorem smooth (h : Atlas.Reconstruction.{u}) : Smooth.{u} :=
  Atlas.smooth transport unit h

#print axioms transport
#print axioms unit
#print axioms smooth

-- Follow proof bodies rather than the module import graph, including private lemmas.
open Lean in
run_cmd do
  let env ← getEnv
  for (src, targets) in [
      (``transport, [``connectedSum_unorientedTransport_holds,
        ``nonempty_orientedDiffeomorph_standardThreeSphere_of_diffeomorph]),
      (``unit, [``nonempty_diffeomorph_connectedSum_sphere_right_unit, ``Transported.rank_one]),
      (``smooth, [``transport, ``unit, ``Atlas.smooth])] do
    let mut seen : NameSet := {}
    let mut queue := #[[src]]
    let mut i := 0
    while h : i < queue.size do
      let path := queue[i]
      i := i + 1
      let some n := path.head? | throwError "Empty path"
      if seen.contains n then continue
      seen := seen.insert n
      if targets.contains n then
        IO.println ("Transport path " ++ String.intercalate " -> " (path.reverse.map Name.toString))
      if targets.all seen.contains then break
      if let some idx := env.getModuleIdxFor? n then
        unless (`PoincareTransport).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
      let some body := (← getConstInfo n).value? (allowOpaque := true) | continue
      for next in body.getUsedConstants do
        unless seen.contains next do queue := queue.push (next :: path)
    for target in targets do
      unless seen.contains target do throwError "Proof of {src} no longer reaches {target}"

end Poincare.Transport

-- FULL RECONSTRUCTION
namespace Poincare
open DifferentialGeometry.Topology.PiecewiseLinear

theorem from_factors (h : Atlas.Reconstruction.{0}) (approximation : PLApproximationManifold.{0} 3)
    (model : PLSmoothingModelCompact.{0} 3) : Problem.Target :=
  from_atlas Transport.transport Transport.unit h approximation model

#print axioms from_factors

open Lean in
run_cmd do
  let some body := (← getConstInfo ``from_factors).value? (allowOpaque := true)
    | throwError "Missing reconstruction proof"
  for dst in [``from_atlas, ``Transport.transport, ``Transport.unit] do
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Reconstruction no longer uses {dst}"

end Poincare
