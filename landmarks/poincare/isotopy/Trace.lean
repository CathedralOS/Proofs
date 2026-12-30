import Seam
import Leaf

namespace Poincare.Isotopy
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors
open Cylinder Flanks Radial Germ Reparametrize ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

theorem caps (ctrl : E.poincareControlled) (next : Extinction.Good Q) :
    Extinction.Good E.capped := by
  intro K
  rcases cap_component E K with ⟨k, ⟨e⟩⟩ | ⟨k, ⟨e⟩⟩
  · exact transfer (F := E.capped.component K) (G := Q.component k) e (next k)
  exact transfer (F := E.capped.component K) (G := E.discarded.component k) e
    (discarded _ (ctrl k))

-- Alter the cap parametrizations only at this transition. The capped
-- components have the same smooth structures, so caps needs no transport.
theorem backward (glue : Binary.{u}) (ctrl : E.poincareControlled)
    (next : Extinction.Good Q) : Extinction.Good M := by
  obtain ⟨d, _, ready⟩ := along E
  let R := replace E d
  have recognized : Extinction.Good R.capped := caps E ctrl next
  intro C
  by_cases hit : Hit R C
  · obtain ⟨a, rfl⟩ := (hit_iff R C).mp hit
    exact component R glue recognized ready a
  obtain ⟨K, ⟨e⟩⟩ := uncut_component R C hit
  exact transfer (F := M.component C) (G := R.capped.component K) e (recognized K)

def Controlled : Prop :=
  ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace Model N] [IsManifold (𝓡 3) ∞ N]
    [T2Space N] [CompactSpace N] [ConnectedSpace N] [SimplyConnectedSpace N],
    ∃ T : FiniteCutCapTrace.{u}, Nonempty (N ≃ₘ⟮𝓡 3, 𝓡 3⟯ (T.stage 0).Carrier) ∧
      T.poincareControlled ∧ T.extinct

theorem smooth (glue : Binary.{u}) (traces : Controlled.{u}) : Smooth.{u} := by
  intro N _ _ _ _ _ _ _
  obtain ⟨T, ⟨e⟩, ctrl, empty⟩ := traces N
  have stages : ∀ i, Extinction.Good (T.stage i) := by
    refine Fin.reverseInduction (motive := fun i => Extinction.Good (T.stage i)) ?_ ?_
    · intro C
      exact (ConnectedComponents.isEmpty_iff_isEmpty.mpr empty).elim C
    exact fun i ih => backward (T.transition i) glue (ctrl i) ih
  let : ConnectedSpace (T.stage 0).Carrier := e.toHomeomorph.connectedSpace_iff.mp inferInstance
  let C := ConnectedComponents.mk (e (Classical.arbitrary N))
  let d := e.trans ((T.stage 0).componentDiffeomorph C)
  obtain ⟨s⟩ := stages 0 C (carry d.toHomeomorph (fun _ => inferInstance))
  exact ⟨d.trans s⟩

/-- info: 'Poincare.Isotopy.backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms backward

/-- info: 'Poincare.Isotopy.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms smooth

end Poincare.Isotopy

namespace Poincare
open DifferentialGeometry.Topology.PiecewiseLinear

theorem from_leaf_gluing (glue : Isotopy.Binary.{0}) (traces : Isotopy.Controlled.{0})
    (approximation : PLApproximationManifold.{0} 3) (model : PLSmoothingModelCompact.{0} 3) :
    Problem.Target :=
  from_PLManifold approximation model (Isotopy.smooth glue traces)

/-- info: 'Poincare.from_leaf_gluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms from_leaf_gluing

open Lean in
run_cmd do
  for (src, dst) in [
      (``from_leaf_gluing, ``from_PLManifold), (``from_leaf_gluing, ``Isotopy.smooth),
      (``Isotopy.smooth, ``Isotopy.backward), (``Isotopy.backward, ``Extinction.uncut_component),
      (``Isotopy.backward, ``Isotopy.component), (``Isotopy.component, ``Isotopy.reconstruct),
      (``Isotopy.reconstruct, ``Isotopy.rejoin), (``Isotopy.reconstruct, ``Stages.step),
      (``Isotopy.backward, ``Isotopy.along), (``Isotopy.along, ``Collars.along),
      (``Isotopy.along, ``Isotopy.extend), (``Isotopy.extend, ``Isotopy.sphere),
      (``Isotopy.sphere,
        ``PartialDiffeomorph.exists_contDiff_compact_isotopy_eqOn_sphere_neighborhood_of_mapsTo_compl_ball)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"

run_cmd Replay.paths ``from_leaf_gluing [`Seam, `Leaf, `Collars, `Reparametrize, `Transition, `Germ,
  `Radial, `Flanks, `Cylinder, `Interiors, `Embedding, `Patches, `Stages, `Prune,
  `Recap, `Bridge, `Walk, `Height, `Winding, `CutsBase, `PoincareAtlas, `PoincareTransport]

end Poincare
