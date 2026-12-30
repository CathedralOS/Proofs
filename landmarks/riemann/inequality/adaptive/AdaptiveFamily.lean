import VariableWeight

noncomputable section
namespace Inequality.Adaptive
open New Real Module Submodule LinearMap Spread

def rate (H : ℝ) : ℝ := (2 * H - 1) / (2 * H)

-- Use the original accuracy b for the moments and only the lower
-- selection accuracy B for the fixed offset in the dimension deficit.
theorem step {s t : ℕ} {W : System s t} [Group W.G] [Fintype W.G] {S T : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    {b B H : ℝ} (hb : 2 ≤ b) (hh : 45 ≤ H) (hB : 0 < B) (space : H * B ^ 2 ≤ b ^ 2)
    (ht : 0 < t) (w : Witness W b S T) (F : Submodule ℂ (Vec t)) :
    ∃ g, gap B (F ⊔ (W.maps g).range) ≤
      (1 - rate H * finrank ℂ S / (t : ℝ)) * gap B F := by
  let U := F.comap w.basis.toLinearMap
  have hF : finrank ℂ U = finrank ℂ F := (w.basis.ofSubmodule' F).finrank_eq
  have hV : finrank ℂ (range w.pr) = t := by simpa [Vec] using w.basis.finrank_eq
  obtain ⟨g, hg⟩ := preimage (H := H) (by linarith) w.unitary w.symmetric w.commutes w.positive
    (ht.trans_eq hV.symm) (by positivity) w.near w.moment U
  rw [hF, hV] at hg
  let source := U.comap (w.pr.rangeRestrict ∘ₗ w.ρ g ∘ₗ w.B)
  let C := w.basis.toLinearMap ∘ₗ (w.pr.rangeRestrict ∘ₗ w.ρ g ∘ₗ w.B) ∘ₗ w.cut
  let embed : F.comap C →ₗ[ℂ] source :=
    (w.cut.domRestrict (F.comap C)).codRestrict source fun x => x.property
  have restricted : finrank ℂ (F.comap C) ≤ finrank ℂ source :=
    LinearMap.finrank_le_finrank_of_injective (f := embed)
      (fun _ _ h => Subtype.ext (w.injective (congrArg Subtype.val h)))
  have bound := ((Nat.cast_le (α := ℝ)).mpr restricted).trans hg
  have gain : (finrank ℂ ↥(F ⊔ C.range) : ℝ) + finrank ℂ (F.comap C) =
      finrank ℂ F + (s : ℝ) := by
    exact_mod_cast (show finrank ℂ ↥(F ⊔ C.range) + finrank ℂ (F.comap C) =
      finrank ℂ F + s by simpa [Vec] using finrank_sup_range_add_finrank_comap C F)
  have bp := two_pos.trans_le hb
  have tp : (0 : ℝ) < t := by exact_mod_cast ht
  have hh' : 0 < H := by linarith
  have err : (3 * H / 2) * (8 * b ^ 2)⁻¹ + (b ^ 8)⁻¹ ≤ rate H / B ^ 2 := by
    have small : (b ^ 8)⁻¹ ≤ (b ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))
    refine (add_le_add le_rfl small).trans ?_
    have half : 1/2 ≤ rate H := by unfold rate;rw [le_div_iff₀ (by positivity)];linarith
    refine le_trans ?_ (div_le_div_of_nonneg_right half (sq_nonneg B))
    field_simp
    linarith only [space, mul_le_mul_of_nonneg_right hh (sq_nonneg B), sq_nonneg B]
  refine ⟨g, ?_⟩
  rw [w.ranges]
  change gap B (F ⊔ C.range) ≤ _
  have identity : (1 - rate H * finrank ℂ S / (t : ℝ)) * gap B F =
      gap B F - finrank ℂ S +
        ((1 + (2 * H - 1) * (finrank ℂ F / (t : ℝ))) / (2 * H) + rate H / B ^ 2) *
          finrank ℂ S := by unfold gap rate; field_simp; ring
  rw [identity]
  unfold gap
  linarith only [gain, bound, w.codim, mul_le_mul_of_nonneg_right err
    (Nat.cast_nonneg (α := ℝ) (finrank ℂ S))]

-- At rank zero the projection vanishes. Near-isometry on the full
-- source already contradicts this, without a separate selection.
private theorem positive {s t : ℕ} {W : System s t} [Group W.G] [Fintype W.G] {S T : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    {b : ℝ} (hb : 2 ≤ b) (w : Witness W b S T) : 0 < t := by
  by_contra! zero
  have dim : finrank ℂ (LinearMap.range w.pr) = 0 := by
    simpa [Vec, Nat.eq_zero_of_le_zero zero] using w.basis.finrank_eq
  have vanish := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp dim)
  have full := w.near ⊤
  rw [finrank_top, vanish, LinearMap.zero_comp, LinearMap.zero_comp,
    New.hilbertSchmidtNorm, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at full
  have rate : (8 * b ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  exact (not_le_of_gt (sub_pos.mpr (mul_lt_of_lt_one_left
    (show (0 : ℝ) < finrank ℂ S by exact_mod_cast w.positive) rate))) full


-- Round the required number of translates up. The first step starting
-- from zero implies rate ≤ 2 even when the full source exceeds the target.
theorem family {s t : ℕ} {W : System s t} [Group W.G] [Fintype W.G] {S T : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    {b H : ℝ} (hb : 2 ≤ b) (hH : 45 ≤ H) (space : H * exp H ^ 2 ≤ b ^ 2)
    (w : Witness W b S T) :
    0 < t ∧ ∃ u : Finset W.G,
      (u.card : ℝ) * finrank ℂ S ≤ t * (2 * H + 4) ∧
      (1 - 4 / exp H ^ 2) * t ≤ finrank ℂ ↥(⨆ g ∈ u, (W.maps g).range) := by
  have ht := positive hb w
  have tp : (0 : ℝ) < t := by exact_mod_cast ht
  have hp := w.positive
  have hr : 0 < rate H := div_pos (by linarith) (by linarith)
  let a : ℝ := rate H * finrank ℂ S / (t : ℝ)
  have pos : 0 < a := by unfold a; positivity
  have choose := step hb hH (exp_pos H) space ht w
  have cap : a ≤ 2 := by
    obtain ⟨g, bound⟩ := choose ⊥
    simp only [gap, finrank_bot, Nat.cast_zero, sub_zero] at bound
    have dim : (finrank ℂ ↥(⊥ ⊔ (W.maps g).range) : ℝ) ≤ t := by
      exact_mod_cast (show finrank ℂ ↥(⊥ ⊔ (W.maps g).range) ≤ t by
        simpa [Vec] using Submodule.finrank_le (⊥ ⊔ (W.maps g).range))
    have tiny : (t : ℝ) / exp H ^ 2 ≤ t / 2 :=
      div_le_div_of_nonneg_left tp.le (by norm_num) (by nlinarith [add_one_le_exp H])
    apply le_of_mul_le_mul_right _ tp
    unfold a at *
    linarith only [bound, dim, mul_le_mul_of_nonneg_left tiny pos.le]
  let l := ⌈2 * H / a⌉₊
  have low : 2 * H ≤ l * a := (div_le_iff₀ pos).mp (Nat.le_ceil _)
  have high : (l : ℝ) * a ≤ 2 * H + 2 := by
    have rounded : (l : ℝ) < 2 * H / a + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith) pos.le)
    linarith only [cap, (lt_div_iff₀ pos).mp (show (l : ℝ) - 1 < 2 * H / a by linarith)]
  obtain ⟨u, card, decay⟩ := Weighted.iterate W.maps choose l
  refine ⟨ht, u, ?_, ?_⟩
  · have price : (l : ℝ) * finrank ℂ S ≤ t * (2 * H + 4) := by
      have ratePaid : 2 * H + 2 ≤ (2 * H + 4) * rate H := by
        have hpH : 0 < H := by linarith
        unfold rate
        field_simp
        linarith
      have bound := high.trans ratePaid
      unfold a at bound
      apply le_of_mul_le_mul_right _ hr
      rw [← mul_div_assoc, div_le_iff₀ tp] at bound
      linarith only [bound]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (Nat.cast_nonneg _)).trans price
  · have shrunk : exp (-(l * a)) ≤ 1 / exp H ^ 2 := by
      refine (exp_le_exp.mpr (neg_le_neg low)).trans_eq ?_
      rw [exp_neg, two_mul, exp_add, sq, one_div]
    have small := decay.trans (mul_le_mul_of_nonneg_right shrunk tp.le)
    unfold gap at small
    rw [show (1 - 4 / exp H ^ 2) * t = (t : ℝ) - t / exp H ^ 2 - 3 * (1 / exp H ^ 2 * t) by ring]
    have positive : 0 ≤ 1 / exp H ^ 2 * t := by positivity
    linarith only [small, positive]

end Inequality.Adaptive
end
