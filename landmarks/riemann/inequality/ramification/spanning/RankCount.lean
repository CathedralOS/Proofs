import SpanRank

noncomputable section
namespace Inequality.Ramification.Spanning
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Frames Matrix Minimum
open Module Submodule
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

variable (X : Ambient D) {B : ℝ}

theorem inside_span {z : Minimum.Vector D} (hz : z ∈ span ℤ (box D X B)) : Inside D X z := by
  let move : Minimum.Vector D →+ (Fin (width D) → A D) :=
    { toFun := fun v => (X⁻¹).val *ᵥ (embed D ∘ v)
      map_zero' := by
        have eq : embed D ∘ (0 : Minimum.Vector D) = 0 := by ext; simp
        rw [eq, mulVec_zero]
      map_add' := by
        intro v w
        have eq : embed D ∘ (v + w) = embed D ∘ v + embed D ∘ w := by ext; simp
        rw [eq, mulVec_add] }
  change ∀ i, move z i ∈ integers (E D)
  induction hz using Submodule.span_induction with
  | mem v hv => exact hv.1
  | zero => simp
  | add _ _ _ _ hx hy =>
    rw [map_add]
    exact fun i => (integers (E D)).add_mem (hx i) (hy i)
  | smul a _ _ hx =>
    rw [map_zsmul]
    exact fun i => (integers (E D)).zsmul_mem (hx i) a

theorem count_by_rank {m : ℕ} (hm : m ≠ 0)
    (large : (width D : ℝ) * (2 * B / m) ^ 2 < 1) :
    Nat.card (box D X B) ≤ m ^ finrank ℚ (span ℚ (box D X B)) := by
  apply span_count _ (count D X hm large).1 hm
  intro v w z hz eq
  apply eq_of_inside D X hm large
  rw [eq, ← Int.cast_smul_eq_zsmul (E D), Int.cast_natCast,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm)]
  exact inside_span D X hz

theorem proper_count {m : ℕ} (hm : m ≠ 0)
    (large : (width D : ℝ) * (2 * B / m) ^ 2 < 1)
    (proper : span (E D) (box D X B) ≠ ⊤) :
    Nat.card (box D X B) ≤ m ^ (finrank ℚ (E D) * (width D - 1)) := by
  apply (count_by_rank D X hm large).trans
  apply Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm)
  simpa only [Minimum.Vector, Module.finrank_pi, Fintype.card_fin] using rank_drop (E D) proper

theorem short_of_many {m : ℕ} (hm : m ≠ 0)
    (large : (width D : ℝ) * (2 * B / m) ^ 2 < 1)
    (many : ∀ X : Ambient D, m ^ (finrank ℚ (E D) * (width D - 1)) < Nat.card (box D X B)) :
    ShortBases D B := by
  apply Minimum.extract
  intro X
  by_contra proper
  exact (many X).not_ge (proper_count D X hm large proper)

end Inequality.Ramification.Spanning
end
