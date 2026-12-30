import MetricInput
import ScalarReaction
import ScalarPropagation
import Extension

namespace Poincare.Width.Scalar
open Set Extinction DifferentialGeometry.Topology.PiecewiseLinear
universe u

variable {H : ℝ} {D : Measurements.{u}} {M : Stage.{u}} {g : SmoothMetric M}
  {T : Observation.{u} H}

def field (S : D.SlabData M g T) (i : Fin (T.eventCount + 1)) (t : ℝ) :=
  D.scalar (T.stage i) (S.metric i t)

/-- Local hypotheses on the scalar function of the actual stage metrics.
    No barrier constant or lower bound occurs here. -/
structure Laws (S : D.SlabData M g T) : Prop where
  continuous : ∀ i, ContinuousOn (fun p : ℝ × (T.stage i).Carrier => field S i p.1 p.2)
    (T.interval i ×ˢ univ)
  equation : ∀ i, ∀ t ∈ T.interval i, T.time i < t → t < H → ∀ x, EquationAt (field S i) t x
  cut : ∀ i : Fin T.eventCount, Nonempty
    (Cut (field S i.castSucc) (T.time i.succ) (field S i.succ (T.time i.succ)))

theorem propagate {S : D.SlabData M g T} (h : Laws S) : Propagation T (field S) :=
  ⟨h.continuous, fun i t ht after before x => (h.equation i t ht after before x).minimum, h.cut⟩

theorem initial {N : Stage.{u}} {g' : SmoothMetric N} (start : N = M) (eq : HEq g' g)
    {b : ℝ} (low : ∀ x, b ≤ D.scalar M g x) : ∀ x, b ≤ D.scalar N g' x := by
  subst N
  cases eq_of_heq eq
  exact low

def Developments : Prop :=
  ∃ D : Measurements.{u}, ∀ (M : Stage.{u}) [SimplyConnectedSpace M.Carrier]
    (g : SmoothMetric M) (n : ℕ), 0 < n →
    ∃ (T : Observation.{u} n) (S : D.SlabData M g T), Laws S

theorem evolution (h : Developments.{u}) : Evolution.{u} := by
  obtain ⟨data, supply⟩ := h
  refine ⟨data, fun N _ metric c hc low n hn => ?_⟩
  obtain ⟨trace, slabs, laws⟩ := supply N metric n hn
  have start := initial slabs.start slabs.initial low
  exact ⟨trace, ⟨⟨slabs, fun i t ht _ x =>
    (propagate laws).lower hc start i t ht x⟩⟩⟩

theorem smooth (plane : Planar) (h : Developments.{u}) : Smooth.{u} :=
  smooth_of_planar plane (histories (evolution h))

theorem target (h : Developments.{0}) (approximation : PLApproximationManifold.{0} 3)
    (model : PLSmoothingModelCompact.{0} 3) : Problem.Target :=
  Width.target (histories (evolution h)) approximation model

/-- info: 'Poincare.Width.Scalar.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms smooth

/-- info: 'Poincare.Width.Scalar.target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms target

open Lean in
run_cmd do
  for (src, dst) in [
      (``target, ``Width.target), (``target, ``histories), (``target, ``evolution),
      (``smooth, ``smooth_of_planar), (``smooth, ``histories), (``smooth, ``evolution),
      (``evolution, ``Propagation.lower), (``evolution, ``propagate),
      (``propagate, ``EquationAt.minimum), (``EquationAt.minimum, ``trace_bound),
      (``slab, ``left_rate)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"
  let modules := [`MetricInput, `WidthEvolution, `ScalarPropagation, `ScalarReaction, `Minimum,
    `ReceiveMinimum, `WidthEndpoints, `WidthObservation, `WidthControl, `WidthBarrier, `EventTimes,
    `ReceiveEvents, `Trace, `Seam, `Leaf, `Collars, `Reparametrize, `Transition, `Germ, `Radial,
    `Flanks, `Cylinder, `Interiors, `Embedding, `Patches, `Stages, `Prune, `Recap, `Bridge,
    `Walk, `Height, `Winding, `CutsBase, `PoincareAtlas, `PoincareTransport, `Normalize]
  Replay.paths ``smooth ([`Extension, `Shell] ++ modules)
  Replay.paths ``target ([`ConeRecognition, `ConePatch, `ConePlacement, `ConeTransition,
    `AlexanderCone, `ReceiveRays] ++ modules)

end Poincare.Width.Scalar
