import WidthEvolution
import MetricConstruction
import OrthonormalFrame
import MetricSeed

namespace Poincare.Width
open DifferentialGeometry DifferentialGeometry.Topology Extinction Set Filter Real
open scoped Topology Manifold ContDiff
noncomputable section
universe u

abbrev SmoothMetric (M : Stage.{u}) := SmoothRiemannianMetric (𝓡 3) M.Carrier

theorem initial_metric (M : Stage.{u}) : Nonempty (SmoothMetric M) :=
  Geometry.nonempty_contMDiffRiemannianMetric_of_sigmaCompact (I := 𝓡 3) (M := M.Carrier)

/-- Functions to be instantiated by scalar curvature, directional Ricci
    curvature and component width. No choice of a continuous frame is needed. -/
structure Measurements where
  scalar : (M : Stage.{u}) → SmoothMetric M → M.Carrier → ℝ
  directional : (M : Stage.{u}) → SmoothMetric M → TangentBundle (𝓡 3) M.Carrier → ℝ
  continuous : ∀ M g, Continuous (directional M g)
  trace : ∀ (M : Stage.{u}) (g : SmoothMetric M) (x : M.Carrier)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)),
    (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) →
    scalar M g x = ∑ i, directional M g ⟨x, b i⟩
  width : (M : Stage.{u}) → SmoothMetric M → ConnectedComponents M.Carrier → ℝ

namespace Measurements

variable (D : Measurements.{u})

theorem initial_bound (M : Stage.{u}) (g : SmoothMetric M) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, -3 / (2 * c) ≤ D.scalar M g x := by
  have compact := Geometry.isCompact_unitTangentBundle_of_isCompact
    (I := 𝓡 3) (M := M.Carrier) g isCompact_univ
  obtain ⟨L, low⟩ := (compact.image (D.continuous M g)).bddBelow
  let c := 1 / (2 * (1 + |L|))
  have fiber_lower : -1 / (2 * c) ≤ L := by
    have eq : -1 / (2 * c) = -(1 + |L|) := by unfold c; field_simp
    rw [eq]
    linarith [neg_abs_le L]
  refine ⟨c, by unfold c; positivity, fun x => ?_⟩
  obtain ⟨v, orthogonal⟩ := pointwise_frame g x
  have unit (i : Fin 3) : g.inner x (v i) (v i) = 1 := by simpa using orthogonal i i
  have trace := D.trace M g x v orthogonal
  have bound (i : Fin 3) : -1 / (2 * c) ≤ D.directional M g ⟨x, v i⟩ :=
    fiber_lower.trans (low ⟨⟨x, v i⟩, ⟨mem_univ _, unit i⟩, rfl⟩)
  rw [trace, Fin.sum_univ_three]
  convert add_le_add (add_le_add (bound 0) (bound 1)) (bound 2) using 1
  ring

/-- All the slab estimates apply to every component of each stage,
    including components discarded in later surgeries. -/
structure SlabData (M : Stage.{u}) (g : SmoothMetric M) {H : ℝ}
    (T : Observation.{u} H) where
  metric : (i : Fin (T.eventCount + 1)) → ℝ → SmoothMetric (T.stage i)
  start : T.stage 0 = M
  initial : HEq (metric 0 0) g
  positive : ∀ i, ∀ t ∈ T.interval i, ∀ p, 0 ≤ D.width (T.stage i) (metric i t) p
  continuous : ∀ i p, ContinuousOn (fun t => D.width (T.stage i) (metric i t) p) (T.interval i)
  jump : ∀ (i : Fin T.eventCount) p, ∃ q,
    (D.width (T.stage i.succ) (metric i.succ (T.time i.succ)) p : EReal) ≤
    liminf (fun s => (D.width (T.stage i.castSucc) (metric i.castSucc s) q : EReal))
      (𝓝[<] (T.time i.succ))
  increment : ∀ i, ∀ t ∈ T.interval i, t < H → ∀ p, ∀ ε > 0, ∃ δ > 0,
    ∀ h ∈ Ioo (0 : ℝ) δ, t + h ∈ T.interval i →
      (D.width (T.stage i) (metric i (t + h)) p - D.width (T.stage i) (metric i t) p) / h ≤
        -2 * π - Observation.halfScalar (M := T.stage i) p
          (D.scalar (T.stage i) (metric i t)) * D.width (T.stage i) (metric i t) p + ε

structure Run (M : Stage.{u}) (g : SmoothMetric M) (c : ℝ) {H : ℝ}
    (T : Observation.{u} H) extends SlabData D M g T where
  lower : ∀ i, ∀ t ∈ T.interval i, t ∉ T.eventTimes →
    ∀ x, -3 / (2 * (t + c)) ≤ D.scalar (T.stage i) (metric i t) x

theorem width_eq {M N : Stage.{u}} [SimplyConnectedSpace M.Carrier]
    {g : SmoothMetric M} {h : SmoothMetric N} (same : N = M) (init : HEq h g)
    (q : ConnectedComponents N.Carrier) (p : ConnectedComponents M.Carrier) :
    D.width N h q = D.width M g p := by
  subst N
  cases eq_of_heq init
  rw [Subsingleton.elim q p]

variable {D} {M : Stage.{u}} {g : SmoothMetric M} {H c : ℝ} {T : Observation.{u} H}

theorem Run.track [SimplyConnectedSpace M.Carrier] (R : D.Run M g c T)
    (p : ConnectedComponents M.Carrier) (terminal : ConnectedComponents T.terminal) :
    Nonempty (T.Slabs c (D.width M g p) terminal) := by
  choose prev jump using R.jump
  let ancestor : (i : Fin (T.eventCount + 1)) → ConnectedComponents (T.stage i).Carrier :=
    Fin.reverseInduction (motive := fun i => ConnectedComponents (T.stage i).Carrier) terminal prev
  refine ⟨{
    component := ancestor
    last := Fin.reverseInduction_last
    value := fun i t => D.width (T.stage i) (R.metric i t) (ancestor i)
    scalar := fun i t => D.scalar (T.stage i) (R.metric i t)
    initial := (D.width_eq R.start R.initial (ancestor 0) p).le
    positive := fun i t ht => R.positive i t ht (ancestor i)
    continuous := fun i => R.continuous i (ancestor i)
    lower := R.lower
    increment := fun i t ht hs => R.increment i t ht hs (ancestor i)
    jump := ?_ }⟩
  intro i
  have step : ancestor i.castSucc = prev i (ancestor i.succ) := Fin.reverseInduction_castSucc i
  rw [step]
  exact jump i (ancestor i.succ)

theorem Run.initial_iso (R : D.Run M g c T) :
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (T.stage 0).Carrier) := by
  rw [R.start]
  exact ⟨Diffeomorph.refl _ _ _⟩

end Measurements

def Evolution : Prop :=
  ∃ D : Measurements.{u}, ∀ (M : Stage.{u}) [SimplyConnectedSpace M.Carrier]
    (g : SmoothMetric M) (c : ℝ), 0 < c → (∀ x, -3 / (2 * c) ≤ D.scalar M g x) →
      ∀ n : ℕ, 0 < n → ∃ T : Observation.{u} n, Nonempty (D.Run M g c T)

theorem histories (evolve : Evolution.{u}) : Histories.{u} := by
  obtain ⟨D, run⟩ := evolve
  intro M _
  obtain ⟨g⟩ := initial_metric M
  obtain ⟨c, hc, low⟩ := D.initial_bound M g
  let p := ConnectedComponents.mk (Classical.arbitrary M.Carrier)
  refine ⟨c, D.width M g p, fun n hn => ?_⟩
  obtain ⟨T, ⟨R⟩⟩ := run M g c hc low n hn
  exact ⟨T, R.initial_iso, T.records_of_slabs hc (by exact_mod_cast hn) (R.track p)⟩

theorem controlled_of_evolution (evolve : Evolution.{u}) : Isotopy.Controlled.{u} :=
  controlled (histories evolve)

end
end Poincare.Width

namespace Poincare.Width
open Real Filter
open scoped Topology

/-- At half-scalar -2π a constant width satisfies the component increment.
    Without the pointwise scalar bound this does not imply the asserted Dini estimate. -/
theorem scalar_control :
    (∀ h : ℝ, (1 - 1) / h ≤ -2 * π - (-2 * π) * 1) ∧
    ¬ UpperRightDiniLE (fun _ => 1) 0 (-2 * π + 3 * 1 / (4 * (0 + 3 / (4 * π)))) := by
  refine ⟨fun h => by simp, fun bad => ?_⟩
  have hp := pi_pos
  obtain ⟨y, hy⟩ := (bad (π / 2) (by positivity)).exists
  rw [slope_def_field, sub_self, zero_div] at hy
  have eq : 3 * 1 / (4 * (0 + 3 / (4 * π))) = π := by field_simp; ring
  linarith

/-- Even constant slabs can violate the one-sided surgery condition. -/
theorem jump_control :
    ¬ ((1 : ℝ) : EReal) ≤ liminf (fun _ : ℝ => ((0 : ℝ) : EReal)) (𝓝[<] (1 : ℝ)) := by
  rw [liminf_const]
  norm_num

/-- info: 'Poincare.Width.controlled_of_evolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms controlled_of_evolution

open Lean in
run_cmd do
  for (src, dst) in [
      (``controlled_of_evolution, ``histories), (``controlled_of_evolution, ``controlled),
      (``histories, ``initial_metric), (``histories, ``Measurements.initial_bound),
      (``initial_metric, ``DifferentialGeometry.Geometry.nonempty_contMDiffRiemannianMetric_of_sigmaCompact),
      (``Measurements.initial_bound, ``pointwise_frame),
      (``Measurements.initial_bound, ``DifferentialGeometry.Geometry.isCompact_unitTangentBundle_of_isCompact),
      (``histories, ``Measurements.Run.track), (``Measurements.Run.track, ``Fin.reverseInduction),
      (``histories, ``Observation.records_of_slabs),
      (``Observation.records_of_slabs, ``Observation.Slabs.comparison),
      (``Observation.Slabs.comparison, ``Observation.Slabs.incoming),
      (``Observation.Slabs.comparison, ``Observation.Slabs.dini),
      (``Observation.Slabs.dini, ``Observation.Slabs.component_bound)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"

end Poincare.Width
