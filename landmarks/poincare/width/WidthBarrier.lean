import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/- Pinned data definitions adapted under Apache 2.0 from differential-geometry
   260d78bde1734eea2c25ed8b015c254d680f481f, Analysis/Calculus/DiniComparison.lean:17,
   Analysis/ODE/ScalarComparison.lean:20 and Analysis/ODE/ScalarThreshold.lean:17. -/
namespace Poincare.Width
open Set Filter Real
open scoped Topology
noncomputable section

def UpperRightDiniLE (f : ℝ → ℝ) (x d : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ y in 𝓝[>] x, slope f x y ≤ d + ε

structure ScalarComparisonHypotheses (c H : ℝ) (E : Set ℝ) (W : ℝ → ℝ) : Prop where
  c_pos : 0 < c
  horizon_pos : 0 < H
  finite_events : E.Finite
  events_subset : E ⊆ Ioc 0 H
  nonneg : ∀ t ∈ Icc 0 H, 0 ≤ W t
  continuous : ∀ t ∈ Icc 0 H, t ∉ E → ContinuousWithinAt W (Icc 0 H) t
  right_continuous : ∀ t ∈ Ico 0 H, ContinuousWithinAt W (Ici t) t
  incoming_jump : ∀ e ∈ E,
    (W e : EReal) ≤ liminf (fun s => (W s : EReal)) (𝓝[<] e)
  dini : ∀ t ∈ Ico 0 H, t ∉ E →
    UpperRightDiniLE W t (-2 * Real.pi + 3 * W t / (4 * (t + c)))

def extinctionThreshold (c A : ℝ) : ℝ :=
  (c ^ (1 / 4 : ℝ) + A / (8 * Real.pi * c ^ (3 / 4 : ℝ))) ^ 4 - c

/-- Add ε(t+c) to the exact solution. The resulting strict supersolution
    gains ε/4 in derivative whenever the two graphs meet. -/
def barrier (c K ε t : ℝ) : ℝ :=
  K * (t + c) ^ (3 / 4 : ℝ) - (8 * π - ε) * (t + c)

theorem derivative {c t : ℝ} (pos : 0 < t + c) (K ε : ℝ) :
    HasDerivAt (barrier c K ε)
      (-2 * π + 3 * barrier c K ε t / (4 * (t + c)) + ε / 4) t := by
  have h := (hasDerivAt_id' t).add_const c
  apply ((((h.rpow_const (p := 3 / 4) (Or.inl pos.ne')).const_mul K).sub
    (h.const_mul (8 * π - ε)))).congr_deriv
  dsimp [barrier]
  rw [Real.rpow_sub_one pos.ne']
  field_simp
  ring

variable {c H : ℝ} {E : Set ℝ} {W : ℝ → ℝ}

theorem incoming (h : ScalarComparisonHypotheses c H E W)
    {b r : ℝ} (hb : b ∈ Ioc 0 H) (hr : r < W b) : ∀ᶠ s in 𝓝[<] b, r < W s := by
  by_cases e : b ∈ E
  · have lim := eventually_lt_of_lt_liminf
      ((EReal.coe_lt_coe_iff.mpr hr).trans_le (h.incoming_jump b e))
    exact lim.mono fun _ hs => EReal.coe_lt_coe_iff.mp hs
  have hlt : ∀ᶠ s in 𝓝[Icc 0 H] b, r < W s :=
    (h.continuous b ⟨hb.1.le, hb.2⟩ e) (Ioi_mem_nhds hr)
  exact nhdsWithin_le_of_mem (Icc_mem_nhdsLT_of_mem hb) hlt

theorem slab (h : ScalarComparisonHypotheses c H E W) {a b K : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ H) (clear : ∀ t ∈ Ioo a b, t ∉ E)
    (start : W a ≤ barrier c K 0 a) : W b ≤ barrier c K 0 b := by
  have tend : Tendsto (fun ε => barrier c K ε b) (𝓝[>] 0) (𝓝 (barrier c K 0 b)) := by
    exact (show Continuous (fun ε => barrier c K ε b) by unfold barrier; fun_prop).continuousWithinAt
  apply ge_of_tendsto tend
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  have strict : W a < barrier c K ε a := by
    have gain := mul_pos hε (add_pos_of_nonneg_of_pos ha h.c_pos)
    unfold barrier at *
    linarith
  have cont {x : ℝ} (hx : 0 ≤ x) : ContinuousAt (barrier c K ε) x :=
    (derivative (add_pos_of_nonneg_of_pos hx h.c_pos) K ε).continuousAt
  have near : ∀ᶠ x in 𝓝[>] a, W x < barrier c K ε x := by
    obtain ⟨q, lo, hi⟩ := exists_between strict
    have left := (h.right_continuous a ⟨ha, hab.trans_le hb⟩).mono Ioi_subset_Ici_self
    filter_upwards [left (Iio_mem_nhds lo), nhdsWithin_le_nhds (cont ha (Ioi_mem_nhds hi))]
      with x hx hy using lt_trans hx hy
  have bound (y : ℝ) (hy : y ∈ Ioo a b) : W y ≤ barrier c K ε y := by
    obtain ⟨x, startx, hx⟩ := (near.and (Ioo_mem_nhdsGT hy.1)).exists
    have inside {z : ℝ} (hz : z ∈ Icc x y) : z ∈ Ioo a b :=
      ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
    have hxy : Icc x y ⊆ Icc 0 H := Icc_subset_Icc (ha.trans hx.1.le) (hy.2.le.trans hb)
    refine image_le_of_liminf_slope_right_lt_deriv_boundary'
      (f' := fun z => -2 * π + 3 * W z / (4 * (z + c)))
      (B' := fun z => -2 * π + 3 * barrier c K ε z / (4 * (z + c)) + ε / 4)
      (fun z hz => (h.continuous z (hxy hz) (clear z (inside hz))).mono hxy) ?_ startx.le
      (fun _ hz => (cont (hxy hz).1).continuousWithinAt)
      (fun _ hz => (derivative (add_pos_of_nonneg_of_pos
        (hxy (Ico_subset_Icc_self hz)).1 h.c_pos) K ε).hasDerivWithinAt) ?_ ⟨hx.2.le, le_rfl⟩
    · intro z hz r hr
      have hz' := inside (Ico_subset_Icc_self hz)
      have d := h.dini z ⟨ha.trans hz'.1.le, hz'.2.trans_le hb⟩ (clear z hz')
      obtain ⟨q, lo, hi⟩ := exists_between hr
      apply Filter.Eventually.frequently
      filter_upwards [d _ (sub_pos.mpr lo)] with s hs
      linarith
    · intro z _ eq
      rw [eq]
      exact lt_add_of_pos_right _ (by positivity)
  by_contra! fail
  obtain ⟨q, lo, hi⟩ := exists_between fail
  have below : ∀ᶠ s in 𝓝[<] b, barrier c K ε s < q :=
    nhdsWithin_le_nhds (cont (ha.trans hab.le) (Iio_mem_nhds lo))
  obtain ⟨s, low, high, hs⟩ := (below.and
    ((incoming h ⟨ha.trans_lt hab, hb⟩ hi).and (Ioo_mem_nhdsLT hab))).exists
  exact (high.trans_le (bound s hs)).not_ge low.le

end
end Poincare.Width

/-- info: 'Poincare.Width.slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Poincare.Width.slab
