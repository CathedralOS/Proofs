import ScalarEndpoints
import ScalarDerivatives
import HalfScalarContinuity
import Ramps

namespace Poincare.Width.Minmax
open Set Filter Extinction DifferentialGeometry.Topology.PiecewiseLinear
open scoped Topology
noncomputable section
universe u

variable {K : Type} {H : ℝ} {D : Measurements.{u}} {M : Stage.{u}}
  {g : SmoothMetric M} {T : Observation.{u} H}

/-- All indices refer to the same metrics and measurements. -/
structure Families (K : Type) (D : Measurements.{u}) (M : Stage.{u}) (g : SmoothMetric M)
    (T : Observation.{u} H) where
  metric : (i : Fin (T.eventCount + 1)) → ℝ → SmoothMetric (T.stage i)
  start : T.stage 0 = M
  initial : HEq (metric 0 0) g
  present : ∀ i, ∀ p : ConnectedComponents (T.stage i).Carrier, ∀ t,
    Presentation.{u} K (D.width (T.stage i) (metric i t) p)

namespace Families
variable (S : Families K D M g T)

def scalar (i : Fin (T.eventCount + 1)) (t : ℝ) :=
  D.scalar (T.stage i) (S.metric i t)

def half (i : Fin (T.eventCount + 1)) (p : ConnectedComponents (T.stage i).Carrier) (t : ℝ) :=
  Observation.halfScalar (M := T.stage i) p (S.scalar i t)

structure Local : Prop where
  continuous : ∀ i, ContinuousOn (fun q : ℝ × (T.stage i).Carrier => S.scalar i q.1 q.2)
    (T.interval i ×ˢ univ)
  equation : ∀ i, ∀ t ∈ T.interval i, T.time i < t → t < H → ∀ x,
    Scalar.ClassicalEquationAt (S.scalar i) t x
  cut : ∀ i : Fin T.eventCount, Nonempty
    (Scalar.Cut (S.scalar i.castSucc) (T.time i.succ) (S.scalar i.succ (T.time i.succ)))
  nearby : ∀ i p, ∀ t ∈ T.interval i, ∃ scale loss : ℝ → ℝ,
    Tendsto scale (𝓝[T.interval i] t) (𝓝 1) ∧ Tendsto loss (𝓝[T.interval i] t) (𝓝 0) ∧
    ∀ᶠ s in 𝓝[T.interval i] t,
      Deforms (S.present i p s) (S.present i p t) (scale s ^ 2) (loss s) ∧
      Deforms (S.present i p t) (S.present i p s) (scale s ^ 2) (loss s)
  surgery : ∀ (i : Fin T.eventCount) p, ∃ q, ∃ scale loss : ℝ → ℝ,
    Tendsto scale (𝓝[<] (T.time i.succ)) (𝓝 1) ∧ Tendsto loss (𝓝[<] (T.time i.succ)) (𝓝 0) ∧
    ∀ᶠ s in 𝓝[<] (T.time i.succ), Deforms (S.present i.castSucc q s)
      (S.present i.succ p (T.time i.succ)) (scale s ^ 2) (loss s)
  ramps : ∀ i p, ∀ t ∈ T.interval i, t < H → ∀ᶠ s in 𝓝[>] t,
    Ramps (S.present i p t) (S.present i p s)
      (Affine.linear (S.half i p) t s) (Affine.offset (S.half i p) t s)

variable [Nonempty K]

def slabs (h : S.Local) : D.SlabData M g T where
  metric := S.metric
  start := S.start
  initial := S.initial
  positive := fun i t _ p => (S.present i p t).nonneg
  continuous := by
    intro i p t ht
    obtain ⟨_, _, unit, zero, both⟩ := h.nearby i p t ht
    exact continuity (S.present i p) unit zero both
  jump := by
    intro i p
    obtain ⟨q, _, _, unit, zero, move⟩ := h.surgery i p
    exact ⟨q, jump (S.present i.castSucc q) _ unit zero move⟩
  increment := by
    intro i t ht before p ε pos
    obtain ⟨b, later, cont⟩ := T.halfScalar_window i p (F := S.scalar i) (h.continuous i) ht before
    obtain ⟨δ, good, slope⟩ := increment
      (rate (S.present i p) later cont (h.ramps i p t ht before)) ε pos
    exact ⟨δ, good, fun r hr _ => slope r hr⟩

theorem laws (h : S.Local) : Scalar.Laws (S.slabs h) :=
  ⟨h.continuous, fun i t ht after before x => (h.equation i t ht after before x).equation, h.cut⟩

end Families

def Supply : Prop :=
  ∃ K : Type, Nonempty K ∧ ∃ D : Measurements.{u}, ∀ (M : Stage.{u}) [SimplyConnectedSpace M.Carrier]
    (g : SmoothMetric M) (n : ℕ), 0 < n →
    ∃ (T : Observation.{u} n) (S : Families K D M g T), S.Local

theorem supply (h : Supply.{u}) : Scalar.Developments.{u} := by
  obtain ⟨K, inhabited, D, build⟩ := h
  refine ⟨D, fun N _ metric n hn => ?_⟩
  obtain ⟨trace, families, localData⟩ := build N metric n hn
  exact ⟨trace, families.slabs localData, families.laws localData⟩

theorem smooth (plane : Planar) (h : Supply.{u}) : Smooth.{u} :=
  Scalar.smooth plane (supply h)

theorem target (h : Supply.{0}) (approximation : PLApproximationManifold.{0} 3)
    (model : PLSmoothingModelCompact.{0} 3) : Problem.Target :=
  Scalar.target (supply h) approximation model

end

/-- info: 'Poincare.Width.Minmax.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms smooth

/-- info: 'Poincare.Width.Minmax.target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms target

open Lean in
run_cmd do
  for (src, dst) in [
      (``smooth, ``Scalar.smooth), (``target, ``Scalar.target),
      (``smooth, ``supply), (``target, ``supply),
      (``supply, ``Families.slabs), (``supply, ``Families.laws),
      (``Families.laws, ``Scalar.ClassicalEquationAt.equation),
      (``Families.slabs, ``continuity), (``Families.slabs, ``jump),
      (``Families.slabs, ``increment), (``Families.slabs, ``rate),
      (``Families.slabs, ``Observation.halfScalar_window)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    let mut found := body.getUsedConstantsAsSet.contains dst
    -- The proof fields of the record can each have their own declaration.
    if src == ``Families.slabs then
      for aux in body.getUsedConstantsAsSet.toList do
        if let some term := (← getConstInfo aux).value? (allowOpaque := true) then
          if term.getUsedConstantsAsSet.contains dst then
            found := true
    unless found do
      throwError "Proof of {src} no longer uses {dst}"
  let modules := [`ScalarEndpoints, `ScalarDerivatives, `Minmax, `Ramps, `ReceiveMinmax,
    `HalfScalarContinuity, `AffineVariation, `MetricInput, `WidthEvolution, `ScalarPropagation, `ScalarReaction, `Minimum,
    `ReceiveMinimum, `WidthEndpoints, `WidthObservation, `WidthControl, `WidthBarrier, `EventTimes,
    `ReceiveEvents, `Trace, `Seam, `Leaf, `Collars, `Reparametrize, `Transition, `Germ, `Radial,
    `Flanks, `Cylinder, `Interiors, `Embedding, `Patches, `Stages, `Prune, `Recap, `Bridge,
    `Walk, `Height, `Winding, `CutsBase, `PoincareAtlas, `PoincareTransport, `Normalize]
  Replay.paths ``smooth ([`Extension, `Shell] ++ modules)
  Replay.paths ``target ([`ConeRecognition, `ConePatch, `ConePlacement, `ConeTransition,
    `AlexanderCone, `ReceiveRays] ++ modules)

end Poincare.Width.Minmax
