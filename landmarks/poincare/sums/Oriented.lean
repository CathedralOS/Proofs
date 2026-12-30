namespace Poincare
open DifferentialGeometry.Topology
open scoped Manifold ContDiff
universe u

abbrev Label := ConnectedClosedOrientedManifold.{u} 3

def forget (M : Label.{u}) : Piece.{u} where
  Carrier := M.Carrier

structure Gluing where
  atlas : ∀ M N : Label.{u}, SmoothConnectedSum
    (orientedBallChart M) (orientedBallChart N) boundaryAttachment

namespace Gluing
open ConnectedSumQuotient
variable (G : Gluing.{u})

noncomputable def sums : Sums.{u} where
  Label := Label.{u}
  piece := forget
  empty := standardThreeSphereLift
  glue := fun M N => (G.atlas M N).toConnectedClosedOrientedManifold

theorem binary : G.sums.BinaryVanKampen := by
  intro M N x y z
  have : ConnectedSpace M.Carrier := M.connected
  have : ConnectedSpace N.Carrier := N.connected
  let c := (orientedBallChart M).toBallChart
  let d := (orientedBallChart N).toBallChart
  let a := boundaryAttachment.1
  let s := G.atlas M N
  let : ChartedSpace Model (ConnectedSumQuotient c d a.toHomeomorph) := s.charts
  exact Neck.quotient_free c d a
    (s.interiorLeft_localDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
      (interiorLeft_injective c d a))
    (s.interiorRight_localDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
      (interiorRight_injective c d a))
    (s.collar_localDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
      (Neck.collar_injective c d a)) x y z

theorem empty : HasSphereDiffeomorph (G.sums.piece G.sums.empty) :=
  ⟨standardThreeSphereLiftDiffeomorph.{u}.symm⟩

-- Both remaining sphere calculations require diffeomorphisms.
def SphereTransport : Prop :=
  ∀ M N : Label.{u},
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier) →
    Nonempty (N.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier) →
    Nonempty ((G.sums.glue M N).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (G.sums.glue G.sums.empty G.sums.empty).Carrier)

def SphereUnit : Prop :=
  Nonempty ((G.sums.glue G.sums.empty G.sums.empty).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
    standardThreeSphereLift.{u}.Carrier)

theorem laws (transport : G.SphereTransport) (unit : G.SphereUnit) : G.sums.SphereLaws := by
  refine ⟨G.empty, ?_⟩
  rintro M N ⟨f⟩ ⟨g⟩
  let e := standardThreeSphereLiftDiffeomorph.{u}
  obtain ⟨h⟩ := transport M N ⟨f.trans e⟩ ⟨g.trans e⟩
  exact ⟨(h.trans unit.some).trans e.symm⟩

theorem smooth (transport : G.SphereTransport) (unit : G.SphereUnit)
    (rebuild : G.sums.Reconstruction) : Smooth.{u} :=
  G.sums.smooth_of_binary G.binary (G.laws transport unit) rebuild

#print axioms orientedBallChart
#print axioms boundaryAttachment
#print axioms Transported.match_radius
#print axioms Transported.radial_unique
#print axioms Neck.zero_scale
#print axioms Neck.missed_seam
#print axioms Neck.remove_ball
#print axioms Neck.bridge
#print axioms Neck.quotient_free
#print axioms binary
#print axioms smooth
end Gluing

open Lean in
run_cmd do
  for (src, dst) in [
      (``Neck.radial_eq, ``Transported.radial_unique),
      (``Transported.radial_unique, ``Transported.match_radius),
      (``Neck.collar_injective, ``Neck.radial_eq),
      (``Neck.split, ``VanKampen.fundamentalGroupEquivFreeProduct),
      (``Neck.adjoin, ``Neck.split), (``Neck.bridge, ``Neck.adjoin), (``Neck.bridge, ``Neck.split),
      (``Neck.overlap, ``Neck.polar), (``Neck.remove_ball, ``Neck.overlap),
      (``Neck.remove_ball, ``Neck.adjoin), (``Neck.quotient_free, ``Neck.remove_ball),
      (``Neck.quotient_free, ``Neck.bridge), (``Neck.quotient_free, ``Neck.positive),
      (``Neck.quotient_free, ``Neck.negative),
      (``Gluing.binary, ``Neck.quotient_free), (``Gluing.binary, ``Neck.collar_injective),
      (``Gluing.laws, ``Gluing.empty), (``Gluing.smooth, ``Gluing.binary),
      (``Gluing.smooth, ``Gluing.laws), (``Gluing.smooth, ``Sums.smooth_of_binary)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"

end Poincare

-- FULL RECONSTRUCTION
namespace Poincare
open DifferentialGeometry.Topology.PiecewiseLinear

theorem from_gluing (G : Gluing.{0}) (transport : G.SphereTransport) (unit : G.SphereUnit)
    (rebuild : G.sums.Reconstruction) (approximation : PLApproximationManifold.{0} 3)
    (model : PLSmoothingModelCompact.{0} 3) : Problem.Target :=
  from_PLManifold approximation model (G.smooth transport unit rebuild)

#print axioms from_gluing

open Lean in
run_cmd do
  let some body := (← getConstInfo ``from_gluing).value? (allowOpaque := true)
    | throwError "Missing oriented reconstruction"
  for dst in [``Gluing.smooth, ``from_PLManifold] do
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Oriented reconstruction no longer uses {dst}"
end Poincare
