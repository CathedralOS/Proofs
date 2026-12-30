import Spanning
import QuotientSize

noncomputable section
namespace Inequality.Ramification.Minimum
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Frames Matrix
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

variable (X : Ambient D) {B : ℝ}

def code (m : ℕ) (v : box D X B) : Fin (width D) → Residues (E D) m :=
  fun i => reduce (E D) m ⟨_, v.property.1 i⟩

theorem divide {m : ℕ} (hm : m ≠ 0) {v w : box D X B}
    (eq : code D X m v = code D X m w) :
    Inside D X ((m : E D)⁻¹ • (v.val - w.val)) := by
  have scalars : embed D ∘ ((m : E D)⁻¹ • (v.val - w.val)) =
      embed D (m : E D)⁻¹ • ((embed D ∘ v.val) - (embed D ∘ w.val)) := by
    funext i
    simp
  have cancel : embed D (m : E D)⁻¹ * embed D (m : E D) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm), map_one]
  intro i
  obtain ⟨q, hq, heq⟩ := (reduce_zero_iff (E D) m
    (⟨_, v.property.1 i⟩ - ⟨_, w.property.1 i⟩)).mp
      (by rw [map_sub]; exact sub_eq_zero.mpr (congrFun eq i))
  change embed D (m : E D) * q =
    ((X⁻¹).val *ᵥ (embed D ∘ v.val)) i - ((X⁻¹).val *ᵥ (embed D ∘ w.val)) i at heq
  rw [scalars, mulVec_smul, mulVec_sub, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
    ← heq, ← mul_assoc, cancel, one_mul]
  exact hq

theorem eq_of_inside {m : ℕ} (hm : m ≠ 0)
    (large : (width D : ℝ) * (2 * B / m) ^ 2 < 1) {v w : box D X B}
    (h : Inside D X ((m : E D)⁻¹ • (v.val - w.val))) : v = w := by
  by_contra ne
  have nonzero : (m : E D)⁻¹ • (v.val - w.val) ≠ 0 :=
    smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hm))
      (sub_ne_zero.mpr fun h => ne (Subtype.ext h))
  obtain ⟨σ, hl⟩ := lower D h nonzero
  apply large.not_ge
  refine hl.trans ?_
  calc
    _ ≤ ∑ _ : Fin (width D), (2 * B / m) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, map_mul, map_inv₀, map_natCast,
        norm_mul, norm_inv, Complex.norm_natCast, map_sub, div_eq_inv_mul, two_mul]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (v.property.2 σ i) (w.property.2 σ i))) (by positivity)
    _ = _ := by simp

theorem separates {m : ℕ} (hm : m ≠ 0)
    (large : (width D : ℝ) * (2 * B / m) ^ 2 < 1) :
    Function.Injective (code D X (B := B) m) :=
  fun _ _ eq => eq_of_inside D X hm large (divide D X hm eq)

theorem count {m : ℕ} (hm : m ≠ 0)
    (large : (width D : ℝ) * (2 * B / m) ^ 2 < 1) :
    Finite (box D X B) ∧ Nat.card (box D X B) ≤
      Ideal.absNorm (Ideal.span {(m : O D)}) ^ width D := by
  have hn : (m : O D) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have := finite_quotient (E D) hn
  have inj := separates D X hm large
  refine ⟨Finite.of_injective _ inj, (Nat.card_le_card_of_injective _ inj).trans_eq ?_⟩
  rw [Nat.card_fun, Nat.card_fin, card_quotient (E D) hn]

/-- Every bounded box is finite. The modulus depends only on the box
    radius and the matrix size, independently of the translate. -/
theorem uniform_count (B : ℝ) :
    ∃ m : ℕ, 0 < m ∧ ∀ X : Ambient D, Finite (box D X B) ∧
      Nat.card (box D X B) ≤ m ^ (Module.finrank ℤ (O D) * width D) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((width D : ℝ) * (2 * B) ^ 2)
  have pos : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hp : 0 < m := by exact_mod_cast pos
  have one : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m from hp)
  have large : (width D : ℝ) * (2 * B / m) ^ 2 < 1 := by
    rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)]
    exact hm.trans_le (le_self_pow₀ one (by decide))
  refine ⟨m, hp, fun X => ?_⟩
  have result := count D X hp.ne' large
  rw [Ideal.absNorm_span_natCast, ← pow_mul] at result
  exact result

end Inequality.Ramification.Minimum
end
