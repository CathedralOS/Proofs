import Chord
import FlowBox

namespace Poincare.Secants

open Set Filter Metric DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Flow
open scoped ContDiff Topology

/-- A transverse line is still transverse in a small neighborhood, measured
by the component in the direction of the vector at its center. -/
private theorem width {v : ℂ → ℂ} (hv : Continuous v) {x : ℂ} (hx : v x ≠ 0)
    (σ : ℝ →ᵃ[ℝ] ℂ) (hs : ∀ u, σ u = x + u • (Complex.I * v x)) :
    ∃ δ > (0 : ℝ), ∀ u ∈ Ioo (-δ) δ, ∀ a b c : ℝ, v (σ u) ≠ c • (σ b - σ a) := by
  have hσ : Continuous σ := by
    rw [show (σ : ℝ → ℂ) = fun u ↦ x + u • (Complex.I * v x) from funext hs]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hc : Continuous (fun u ↦ (v (σ u) / v x).re) :=
    Complex.continuous_re.comp ((hv.comp hσ).div_const _)
  have h0 : (0 : ℝ) ∈ {u : ℝ | (0 : ℝ) < (v (σ u) / v x).re} := by simp [hs, div_self hx]
  obtain ⟨δ, hδ, hgood⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hc).mem_nhds h0)
  refine ⟨δ, hδ, ?_⟩
  intro u hu a b c h
  have pos : (0 : ℝ) < (v (σ u) / v x).re :=
    hgood (by simpa only [mem_ball, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using hu)
  rw [h, hs b, hs a, add_sub_add_left_eq_sub, ← sub_smul, smul_smul,
    Complex.real_smul, ← mul_assoc, mul_div_cancel_right₀ _ hx] at pos
  simp at pos

theorem no_recurrence (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : Continuous v)
    (hn : ∀ z, v z ≠ 0) (hd : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    (σ : ℝ →ᵃ[ℝ] ℂ) {ε : ℝ} (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ)
    (hs : e.source = Ioo (-ε) ε ×ˢ Ioo (-ε) ε)
    (he : ∀ p, e p = φ p.2 (σ p.1))
    (trans : ∀ u ∈ Ioo (-ε) ε, ∀ a b c : ℝ, v (σ u) ≠ c • (σ b - σ a))
    {z : ℂ} (returns : ∀ T : ℝ, ∃ t ≥ T, ∃ u ∈ Ioo (-ε) ε, φ t z = σ u) : False := by
  obtain ⟨s, _, a, ha, hsa⟩ := returns 0
  obtain ⟨t, ht, b, hb, htb⟩ := returns (s + 1)
  have hhit : φ (t - s) (σ a) = σ b := by
    rw [← hsa, ← φ.map_add, sub_add_cancel, htb]
  let r := max |a| |b|
  have hr : r < ε := max_lt (abs_lt.mpr ha) (abs_lt.mpr hb)
  have haK : a ∈ Icc (-r) r := abs_le.mp (le_max_left |a| |b|)
  have hbK : b ∈ Icc (-r) r := abs_le.mp (le_max_right |a| |b|)
  obtain ⟨T, hT, ⟨d, hdK, ret⟩, avoid⟩ :=
    exists_first_return_to_transverse_segment φ e hs he hr haK
      ⟨t - s, by linarith, b, hbK, hhit.symm⟩
  have sub : segment ℝ (σ a) (φ T (σ a)) ⊆ σ '' Icc (-r) r := by
    rw [← ret, ← image_segment]
    exact image_mono ((convex_Icc _ _).segment_subset haK hdK)
  have sep (w : ℂ) (hw : w ∈ segment ℝ (σ a) (φ T (σ a))) (c : ℝ) :
      v w ≠ c • (φ T (σ a) - σ a) := by
    obtain ⟨u, hu, rfl⟩ := sub hw
    rw [← ret]
    exact trans u ⟨by linarith [hu.1], by linarith [hu.2]⟩ _ _ _
  obtain ⟨u, hu, hu'⟩ := hit φ hv hn hd hT sep
  exact avoid u hu (sub hu')

/-- A complete nonsingular smooth plane flow eventually leaves any compact set. -/
theorem eventually_outside (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hn : ∀ z, v z ≠ 0) (hd : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    {K : Set ℂ} (hK : IsCompact K) (z : ℂ) : ∀ᶠ t in atTop, φ t z ∉ K := by
  by_contra h
  obtain ⟨x, _, cluster⟩ := hK.exists_mapClusterPt_of_frequently h
  let σ : ℝ →ᵃ[ℝ] ℂ := AffineMap.const ℝ ℝ x +
    (LinearMap.toSpanSingleton ℝ ℂ (Complex.I * v x)).toAffineMap
  obtain ⟨δ, hδ, good⟩ := width hv.continuous (hn x) σ (fun _ ↦ rfl)
  obtain ⟨ε, hε, e, hs, _, _, he⟩ := exists_smooth_planar_flowBox φ hv hd (hn x)
  let r := min δ ε
  have hr : 0 < r := lt_min hδ hε
  let R := Ioo (-r) r ×ˢ Ioo (-r) r
  let d := e.restrOpen R (isOpen_Ioo.prod isOpen_Ioo)
  have sub : Ioo (-r) r ⊆ Ioo (-ε) ε :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have ds : d.source = R := by
    change e.source ∩ R = R
    rw [hs]
    exact inter_eq_right.mpr (prod_mono sub sub)
  have de (p : ℝ × ℝ) : d p = φ p.2 (σ p.1) := he p
  have zero : d (0, 0) = x := by
    change e (0, 0) = x
    rw [he]
    simp
  have target : x ∈ d.target := zero ▸ d.map_source (by
    rw [ds]
    exact ⟨⟨neg_neg_of_pos hr, hr⟩, ⟨neg_neg_of_pos hr, hr⟩⟩)
  have visits : ∀ T : ℝ, ∃ t ≥ T, φ t z ∈ d.target :=
    frequently_atTop.mp (mapClusterPt_iff_frequently.mp cluster d.target
      (d.open_target.mem_nhds target))
  exact no_recurrence φ hv.continuous hn hd σ d ds de
    (fun u hu ↦ good u (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hu))
    (exists_transverse_hit_after φ d ds de visits)

/-- info: 'Poincare.Secants.eventually_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_outside

end Poincare.Secants
