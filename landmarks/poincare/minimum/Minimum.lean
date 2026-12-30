import ReceiveMinimum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

namespace Poincare.Width.Scalar
open Set Filter
open scoped Topology
noncomputable section

def AtMinimum {X : Type*} (F : ℝ → X → ℝ) (t : ℝ) (x : X) : Prop :=
  F t x < 0 → (∀ y, F t x ≤ F t y) →
    ∃ d : ℝ, HasDerivWithinAt (fun s => F s x) d (Iic t) t ∧ 2 * (F t x)^2 / 3 ≤ d

def floorAt (c t : ℝ) : ℝ := -3 / (2 * (t + c))

theorem derivative {c t : ℝ} (pos : 0 < t + c) :
    HasDerivAt (floorAt c) (2 * (floorAt c t)^2 / 3) t := by
  have den := ((hasDerivAt_id' t).add_const c).const_mul (2 : ℝ)
  apply ((hasDerivAt_const t (-3 : ℝ)).div den (by positivity)).congr_deriv
  unfold floorAt
  field_simp
  ring

theorem left_rate {a t d : ℝ} {f : ℝ → ℝ} (ha : a < t)
    (low : ∀ s ∈ Icc a t, f t ≤ f s) (deriv : HasDerivWithinAt f d (Iic t) t) :
    d ≤ 0 := by
  have limit : Tendsto (slope f t) (𝓝[<] t) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp deriv).mono_left
      (nhdsWithin_mono _ fun s (h : s ∈ Iio t) => by
        change s < t at h
        exact ⟨h.le, h.ne⟩)
  apply le_of_tendsto limit
  filter_upwards [Ioo_mem_nhdsLT ha] with s hs
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (low s ⟨hs.1.le, hs.2.le⟩)) (sub_nonpos.mpr hs.2.le)

/-- A violation determines a strictly later minimum of the gap in space and time. -/
private theorem negative {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {a b c : ℝ} {F : ℝ → X → ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (cont : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (Icc a b ×ˢ univ))
    (initial : ∀ x, -3 / (2 * (a + c)) ≤ F a x) (x : X) (hab : a ≤ b)
    (bad : F b x < floorAt c b) :
    ∃ t ∈ Ioc a b, ∃ y, F t y < floorAt c t ∧ (∀ z, F t y ≤ F t z) ∧
      ∀ s ∈ Icc a t, F t y - floorAt c t ≤ F s y - floorAt c s := by
  let gap (p : ℝ × X) := F p.1 p.2 - floorAt c p.1
  have smooth : ContinuousOn gap (Icc a b ×ˢ univ) := by
    refine cont.sub fun p hp => ?_
    exact ((derivative (add_pos_of_nonneg_of_pos (ha.trans hp.1.1) hc)).continuousAt.comp
      (continuousAt_fst (p := p))).continuousWithinAt
  have edge : (b, x) ∈ Icc a b ×ˢ (univ : Set X) := ⟨⟨hab, le_rfl⟩, mem_univ _⟩
  obtain ⟨⟨t, y⟩, ht, minim⟩ :=
    (isCompact_Icc.prod isCompact_univ).exists_isMinOn ⟨_, edge⟩ smooth
  have time : t ∈ Icc a b := ht.1
  have minat (s : ℝ) (hs : s ∈ Icc a b) (z : X) :
      F t y - floorAt c t ≤ F s z - floorAt c s :=
    @minim (s, z) ⟨hs, mem_univ z⟩
  have below : F t y < floorAt c t :=
    sub_neg.mp ((minat b ⟨hab, le_rfl⟩ x).trans_lt (sub_neg.mpr bad))
  have later : a < t := time.1.lt_of_ne fun e => by
    subst t
    exact below.not_ge (initial y)
  refine ⟨t, ⟨later, time.2⟩, y, below, fun z => ?_, fun s hs => ?_⟩
  · linarith only [minat t time z]
  · exact minat s ⟨hs.1, hs.2.trans time.2⟩ y

private theorem contradiction_at {r b d : ℝ} (below : r < b) (neg : b < 0)
    (growth : 2 * r^2 / 3 ≤ d) (contact : d ≤ 2 * b^2 / 3) : False := by
  rw [pow_two] at growth
  rw [pow_two] at contact
  exact Transported.minimum_growth ℝ (· * ·) (fun r => 2 * r / 3) 0 (· < ·) (· ≤ ·) False
    (fun _ _ _ => lt_trans) (fun _ _ _ => mul_lt_mul_of_neg_right)
    (fun _ _ _ => mul_lt_mul_of_neg_left)
    (fun _ _ h => div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h (by norm_num)) (by norm_num))
    (fun _ _ _ => le_trans) (fun _ _ => not_le.mpr) _ _ _ below neg growth contact

/-- Compare on a compact space-time rectangle. At a negative minimum of
    the gap the spatial point minimizes the scalar at that time. The time
    can be the final endpoint, so only a left derivative is used. -/
theorem slab {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {a b c : ℝ} {F : ℝ → X → ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (cont : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (Icc a b ×ˢ univ))
    (evolve : ∀ t ∈ Ioc a b, ∀ x, AtMinimum F t x)
    (initial : ∀ x, -3 / (2 * (a + c)) ≤ F a x) (x : X) (hab : a ≤ b) :
    -3 / (2 * (b + c)) ≤ F b x := by
  by_contra! bad
  obtain ⟨t, ht, y, below, spatial, low⟩ := negative hc ha cont initial x hab bad
  have pos : 0 < t + c := add_pos_of_nonneg_of_pos (ha.trans ht.1.le) hc
  have neg : floorAt c t < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  obtain ⟨d, rate, growth⟩ := evolve t ht y (below.trans neg) spatial
  apply contradiction_at below neg growth
  apply sub_nonpos.mp
  apply left_rate (f := fun s => F s y - floorAt c s) ht.1 low
  exact rate.sub (derivative pos).hasDerivWithinAt

open Lean in
run_cmd do
  for (src, dst) in [(``slab, ``negative), (``slab, ``contradiction_at),
      (``contradiction_at, ``Transported.minimum_growth)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"

end
end Poincare.Width.Scalar
