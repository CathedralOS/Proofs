import ReceiveMinmax
import WidthEvolution

namespace Poincare.Width.Minmax
open Filter Set
open scoped Topology
noncomputable section
universe u

/-- An infimum of uniform bounds. Maxima need not be attained. -/
structure Presentation (K : Type) (w : ℝ) where
  Family : Type u
  area : Family → K → ℝ
  nonnegative : ∀ a k, 0 ≤ area a k
  value : IsGLB {z : ℝ | ∃ a, ∀ k, area a k ≤ z} w

variable {K : Type} {w v c d : ℝ}
  (P : Presentation.{u} K w) (Q : Presentation.{u} K v)

include P in
theorem Presentation.nonneg [Nonempty K] : 0 ≤ w := by
  obtain ⟨k⟩ := ‹Nonempty K›
  apply P.value.2
  rintro z ⟨a, bound⟩
  exact (P.nonnegative a k).trans (bound k)

theorem Presentation.near {ε : ℝ} (pos : 0 < ε) :
    ∃ a, ∀ k, P.area a k ≤ w + ε := by
  by_contra! bad
  have large : w + ε ≤ w := by
    apply P.value.2
    rintro z ⟨a, bound⟩
    obtain ⟨k, hk⟩ := bad a
    exact hk.le.trans (bound k)
  exact (lt_add_of_pos_right w pos).not_ge large

/-- The replacement must work simultaneously at every slice. -/
def Deforms (c d : ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∀ a, ∃ b, ∀ k, Q.area b k ≤ c * P.area a k + d + η

theorem comparison (hc : 0 ≤ c) (deform : Deforms P Q c d) : v ≤ c * w + d := by
  let Error := {ε : ℝ // 0 < ε}
  let radius := fun ε : Error => ε.val / (c + 1)
  have pos (ε : Error) : 0 < radius ε := div_pos ε.property (by positivity)
  choose source near using fun ε => P.near (pos ε)
  choose target bound using fun ε => deform _ (pos ε)
  refine Transported.minmax_bound P.Family Q.Family K ℝ Error P.area Q.area (· ≤ ·)
    (fun ε x => c * x + d + radius ε) (fun ε => w + radius ε)
    (fun ε => c * w + d + ε.val) v (fun _ _ _ => le_trans)
    (fun _ _ _ h => add_le_add (add_le_add (mul_le_mul_of_nonneg_left h hc) le_rfl) le_rfl) source target near bound
    (fun b _ hb => Q.value.1 ⟨b, hb⟩) ?_ _ ?_
  · intro ε
    have eq : radius ε * (c + 1) = ε.val := div_mul_cancel₀ _ (by positivity)
    linarith
  · exact fun x hx => le_of_forall_pos_le_add (fun ε h => hx ⟨ε, h⟩)

theorem jump {t : ℝ} {w : ℝ → ℝ} (P : ∀ s, Presentation.{u} K (w s))
    (Q : Presentation.{u} K v) {scale loss : ℝ → ℝ}
    (unit : Tendsto scale (𝓝[<] t) (𝓝 1)) (zero : Tendsto loss (𝓝[<] t) (𝓝 0))
    (map : ∀ᶠ s in 𝓝[<] t, Deforms (P s) Q (scale s ^ 2) (loss s)) :
    (v : EReal) ≤ liminf (fun s => (w s : EReal)) (𝓝[<] t) := by
  have ratio : Tendsto (fun s => (v - loss s) / scale s ^ 2) (𝓝[<] t) (𝓝 v) := by
    simpa using! ((tendsto_const_nhds (x := v)).sub zero).div (unit.pow 2) (by norm_num)
  have lower := EReal.tendsto_coe.mpr ratio
  rw [← lower.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [map, unit.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))] with s hs pos
  apply EReal.coe_le_coe
  apply (div_le_iff₀ (sq_pos_of_pos pos)).mpr
  linarith [comparison (P s) Q (sq_nonneg (scale s)) hs]

theorem continuity {t : ℝ} {w : ℝ → ℝ} {I : Set ℝ} (P : ∀ s, Presentation.{u} K (w s))
    {scale loss : ℝ → ℝ}
    (unit : Tendsto scale (𝓝[I] t) (𝓝 1)) (zero : Tendsto loss (𝓝[I] t) (𝓝 0))
    (both : ∀ᶠ s in 𝓝[I] t, Deforms (P s) (P t) (scale s ^ 2) (loss s) ∧
      Deforms (P t) (P s) (scale s ^ 2) (loss s)) : ContinuousWithinAt w I t := by
  have lo : Tendsto (fun s => (w t - loss s) / scale s ^ 2) (𝓝[I] t) (𝓝 (w t)) := by
    simpa using! ((tendsto_const_nhds (x := w t)).sub zero).div (unit.pow 2) (by norm_num)
  have hi : Tendsto (fun s => scale s ^ 2 * w t + loss s) (𝓝[I] t) (𝓝 (w t)) := by
    simpa using! ((unit.pow 2).mul_const (w t)).add zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [both, unit.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))] with s hs pos
    apply (div_le_iff₀ (sq_pos_of_pos pos)).mpr
    linarith [comparison (P s) (P t) (sq_nonneg (scale s)) hs.1]
  · filter_upwards [both] with s hs using comparison (P t) (P s) (sq_nonneg _) hs.2

/-- Pointwise comparison of entire families with an affine map.
    Only its value and right derivative at the starting time matter. -/
def Variation {w : ℝ → ℝ} (P : ∀ s, Presentation.{u} K (w s)) (t ρ : ℝ) : Prop :=
  ∃ a b : ℝ → ℝ, a t = 1 ∧ b t = 0 ∧
    HasDerivWithinAt a (-ρ) (Ioi t) t ∧ HasDerivWithinAt b (-2 * Real.pi) (Ioi t) t ∧
    ∀ᶠ s in 𝓝[>] t, Deforms (P t) (P s) (a s) (b s)

theorem increment {w : ℝ → ℝ} {P : ∀ s, Presentation.{u} K (w s)}
    {t ρ : ℝ} (h : Variation P t ρ) (ε : ℝ) (pos : 0 < ε) :
    ∃ δ > 0, ∀ r ∈ Ioo (0 : ℝ) δ,
      (w (t + r) - w t) / r ≤ -2 * Real.pi - ρ * w t + ε := by
  obtain ⟨a, b, start, offset, linear, shift, change⟩ := h
  have positive : ∀ᶠ s in 𝓝[>] t, 0 < a s :=
    linear.continuousWithinAt.eventually (Ioi_mem_nhds (by rw [start]; norm_num : 0 < a t))
  have derivative : HasDerivWithinAt (fun s => a s * w t + b s)
      (-2 * Real.pi - ρ * w t) (Ioi t) t := by
    rw [show -2 * Real.pi - ρ * w t = -ρ * w t + -2 * Real.pi by ring]
    exact (linear.mul_const (w t)).add shift
  have limit := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t by simp)).mp derivative
  have enough := limit.eventually (Iio_mem_nhds (lt_add_of_pos_right _ pos))
  obtain ⟨z, ht, good⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((change.and positive).and enough)
  refine ⟨z - t, sub_pos.mpr ht, fun r hr => ?_⟩
  obtain ⟨⟨move, ha⟩, small⟩ := good (show t + r ∈ Ioo t z by constructor <;> linarith [hr.1, hr.2])
  change slope _ _ _ < _ at small
  rw [slope_def_field, start, offset, one_mul, add_zero, add_sub_cancel_left] at small
  exact le_trans (div_le_div_of_nonneg_right
    (sub_le_sub (comparison (P t) (P (t + r)) ha.le move) (le_refl (w t))) hr.1.le) small.le

/-- Choosing a replacement separately at each slice can turn width one
    into the spurious upper bound zero. Both costs are bounded and each
    supremum is attained. -/
theorem separate_choices_fail :
    ∃ (area : Bool → Bool → ℝ),
      IsGLB {z : ℝ | ∃ a, ∀ k, area a k ≤ z} 1 ∧ ∀ k, ∃ a, area a k = 0 := by
  refine ⟨fun a k => if a = k then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · rintro z ⟨a, all⟩
    simpa using all a
  · exact fun z low => low ⟨true, by intro k; cases k <;> norm_num⟩
  · intro k
    exact ⟨!k, by cases k <;> simp⟩

/-- Without vanishing error, jumps from zero to one are possible. -/
theorem fixed_loss :
    ∃ (P : Presentation.{0} Unit 0) (Q : Presentation.{0} Unit 1), Deforms P Q 1 1 ∧ ¬ (1 : ℝ) ≤ 0 := by
  let P : Presentation.{0} Unit 0 :=
    ⟨Unit, fun _ _ => 0, fun _ _ => le_rfl, ⟨by rintro z ⟨a, h⟩; exact h (),
      fun _ low => low ⟨(), fun _ => le_rfl⟩⟩⟩
  let Q : Presentation.{0} Unit 1 :=
    ⟨Unit, fun _ _ => 1, fun _ _ => zero_le_one, ⟨by rintro z ⟨a, h⟩; exact h (),
      fun _ low => low ⟨(), fun _ => le_rfl⟩⟩⟩
  exact ⟨P, Q, fun η pos _ => ⟨(), fun _ => by dsimp [P,Q]; linarith⟩, by norm_num⟩

end

open Lean in
run_cmd do
  for n in [``comparison, ``continuity, ``jump, ``increment, ``separate_choices_fail, ``fixed_loss] do
    unless (← collectAxioms n).all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axiom in {n}"
  for (src, dst) in [(``comparison, ``Transported.minmax_bound), (``jump, ``comparison),
      (``continuity, ``comparison), (``increment, ``comparison)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"

end Poincare.Width.Minmax
