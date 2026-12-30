import CompactCharts
import Differential

namespace Poincare.Straighten

open Set Metric Topology
open DifferentialGeometry.Topology.Manifold (AtlasOn)
open scoped Manifold ContDiff

/-- Check one chart per point. The chosen chart can depend on the point. -/
def InOneChart {O : Set Model} (A : AtlasOn G O) (q : Model → Model) (K : Set Model) : Prop :=
  ∀ x ∈ K, ∃ a ∈ A.charts, x ∈ a.source ∧ Regular (q ∘ a.symm) (a x)

/-- The only local input. The correction is an open embedding on O. The
derivative and smoothness tests are imposed just over K. -/
def Local : Prop :=
  ∀ {O : Set Model}, IsOpen O → O ⊆ ball 0 1 →
    ∀ A : AtlasOn G O, Small A → ∀ K : Set Model, IsCompact K → K ⊆ O → K.Nonempty →
    ∃ q : OpenPartialHomeomorph Model Model, q.source = O ∧
      (∀ x ∈ O, dist (q x) x < infDist x Oᶜ / 2) ∧ InOneChart A q K

/-- Pass to any old chart by differentiating its transition to the witness. -/
theorem InOneChart.all {O K : Set Model} {A : AtlasOn G O} {q : Model → Model}
    (h : InOneChart A q K) {b : OpenPartialHomeomorph Model Model}
    (hb : b ∈ A.charts) {y : Model} (hy : y ∈ b.target) (hk : b.symm y ∈ K) :
    Regular (q ∘ b.symm) y := by
  obtain ⟨a, ha, hx, hr⟩ := h _ hk
  let f := b.symm ≫ₕ a
  have hs : y ∈ f.source := ⟨hy, hx⟩
  have hf : Regular f y := regular_of_mem (A.compatible _ hb _ ha) hs
  have hq : Regular (q ∘ a.symm) (f y) := hr
  apply (hq.comp hf).congr
  filter_upwards [f.open_source.mem_nhds hs] with z hz
  change q (b.symm z) = q (a.symm (a (b.symm z)))
  exact congrArg q (a.left_inv hz.2).symm

/-- Extend a local change by the identity and check the restricted
transitions in both directions. No smoothness of the extension itself
at the boundary of O is used. -/
theorem replacement (h : Local) : Replacement G := by
  intro O ho bound A small K hk sub
  by_cases ne : K.Nonempty
  · obtain ⟨q, hq, near, one⟩ := h ho bound A small K hk sub ne
    have hs : q.source ⊆ closedBall 0 1 := hq.symm ▸ bound.trans ball_subset_closedBall
    obtain ⟨F, fi, fo⟩ := Approximation.extend hs (by rw [hq]; exact near)
    rw [hq] at fi fo
    refine ⟨F, fo, fun b hb V hv into core ↦ ?_⟩
    apply mem_of_regular
    intro y hy
    apply (one.all hb (into hy.2) (core hy.2)).congr
    filter_upwards [b.open_target.mem_nhds (into hy.2)] with z hz
    exact fi (A.source_subset b hb (b.map_target hz))
  refine ⟨Homeomorph.refl _, fun _ _ ↦ rfl, fun b _ V hv _ core ↦ ?_⟩
  apply mem_of_regular
  intro y hy
  exact (ne ⟨b.symm y, core hy.2⟩).elim

universe u

theorem smoothing (h : Local) : Smoothing.{u} := by
  intro M _ _ _ _
  obtain ⟨A, _⟩ := compact_atlas (X := M) (replacement h)
  let _ := A.chartedSpace
  let _ : HasGroupoid M G := A.hasGroupoid
  exact ⟨A.chartedSpace, IsManifold.mk' (𝓡 3) ∞ M⟩

/-- info: 'Poincare.Straighten.smoothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms smoothing

open Lean in
run_cmd do
  for n in [``mem_of_regular, ``regular_of_mem, ``cube, ``replacement] do
    unless (← collectAxioms n).all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axiom in {n}"
  for (src, dst) in [
      (``smoothing, ``compact_atlas), (``smoothing, ``replacement), (``smoothing, ``IsManifold.mk'),
      (``compact_atlas, ``Approximation.unit_chart), (``compact_atlas, ``join),
      (``join, ``overlap), (``join, ``Small.overlap_small),
      (``replacement, ``Approximation.extend), (``replacement, ``mem_of_regular),
      (``replacement, ``InOneChart.all), (``InOneChart.all, ``regular_of_mem),
      (``InOneChart.all, ``Regular.comp), (``InOneChart.all, ``Regular.congr),
      (``mem_of_regular, ``OpenPartialHomeomorph.contDiffAt_symm)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} has lost {dst}"
    for forbidden in [``Approximation.of_manifold, ``Approximation.smoothing_compact,
        ``smoothing_of_PL, ``DifferentialGeometry.Topology.PiecewiseLinear.plSmoothingCompact_of_plSmoothingModelCompact] do
      if body.getUsedConstantsAsSet.contains forbidden then
        throwError "Unexpected PL dependency of {src} on {forbidden}"

end Poincare.Straighten
