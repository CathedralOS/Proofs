import FromHecke

noncomputable section
namespace Inequality.Adaptive
open New Module LinearMap Finset Weighted
open scoped InnerProductSpace

-- At weight H − 1, use the tangent at H times the full source size.
-- The extra error grows linearly in H, while the contraction loss is 1/(2H).
theorem tangent {x y p α ε H : ℝ} (hp : 0 < p) (ha : α ≤ 1) (he : 0 ≤ ε) (hh : 1 ≤ H)
    (total : (1 - ε) * p ≤ y)
    (cs : (x + (H - 1) * y) ^ 2 ≤
      ((H - 1) ^ 2 + (2 * H - 1) * α) * ((1 + ε) * p ^ 2)) :
    x ≤ ((1 + (2 * H - 1) * α) / (2 * H) + (3 * H / 2 - 1) * ε) * p := by
  have pos : 0 < H := by linarith
  field_simp
  apply le_of_mul_le_mul_right _ hp
  linarith only [cs, sq_nonneg (x + (H - 1) * y - H * p),
    mul_le_mul_of_nonneg_right total (show 0 ≤ 2 * H * p * (H - 1) by
      have : 0 ≤ H - 1 := by linarith
      positivity),
    mul_le_mul_of_nonneg_right ha (show 0 ≤ (2 * H - 1) * ε * p ^ 2 by
      have : 0 ≤ 2 * H - 1 := by linarith
      positivity)]

variable {S T G : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    [Group G] {ρ : Representation ℂ G T} {P : T →ₗ[ℂ] T} {B : S →ₗ[ℂ] T} {ε : ℝ}

-- The same lower bound applies on every preimage, including the entire
-- source for the full projection. Adapted from FewTranslates.lean, 255–284
-- of the local Averaging module.
private theorem lower
    (unitary : ∀ (g : G) (x y : T), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (symm : P.IsSymmetricProjection) (stable : ∀ g, Commute P (ρ g))
    (near : IsNearIsometry (P ∘ₗ B) ε) (g : G) (W : Submodule ℂ T) (sub : W ≤ range P)
    (U : Submodule ℂ S) (inside : ∀ x ∈ U, P (ρ g (B x)) ∈ W) :
    finrank ℂ U - ε * finrank ℂ S ≤ hilbertSchmidtNorm (orthoProj W ∘ₗ ρ g ∘ₗ B) ^ 2 := by
  have agree (x : S) (hx : x ∈ U) : ρ g (P (B x)) = orthoProj W (ρ g (B x)) := by
    have orth (w : T) (hw : w ∈ W) : ⟪ρ g (B x) - P (ρ g (B x)), w⟫_ℂ = 0 := by
      obtain ⟨y, rfl⟩ := sub hw
      simp [← symm.isSymmetric _ y, ← mul_apply_eq_comp P P, symm.isIdempotentElem.eq]
    rw [← mul_apply_eq_comp, ← (stable g).eq, mul_apply_eq_comp]
    exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (inside x hx) orth).symm
  refine (near U).trans (pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) ?_ 2)
  refine (hilbertSchmidtNorm_le_of_norm_le fun x => ?_).trans
    (hilbertSchmidtNorm_comp_orthoProj_le _ U)
  have norm (y : T) : ‖ρ g y‖ = ‖y‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), unitary, ← norm_eq_sqrt_re_inner]
  change ‖P (B (orthoProj U x))‖ ≤ ‖orthoProj W (ρ g (B (orthoProj U x)))‖
  rw [← agree (orthoProj U x) (U.starProjection_apply_mem x), norm]

theorem preimage [Fintype G] {H : ℝ} (hh : 1 ≤ H)
    (unitary : ∀ (g : G) (x y : T), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (symm : P.IsSymmetricProjection) (stable : ∀ g, Commute P (ρ g))
    (hp : 0 < finrank ℂ S) (ht : 0 < finrank ℂ (range P)) (he : 0 ≤ ε)
    (near : IsNearIsometry (P ∘ₗ B) ε)
    (moment : finrank ℂ (range P) * ∑ g : G, hilbertSchmidtNorm (B.adjoint ∘ₗ ρ g ∘ₗ B) ^ 2 ≤
      Fintype.card G * ((1 + ε) * finrank ℂ S ^ 2))
    (F : Submodule ℂ (range P)) :
    ∃ g : G, (finrank ℂ (F.comap (P.rangeRestrict ∘ₗ ρ g ∘ₗ B)) : ℝ) ≤
      ((1 + (2 * H - 1) * (finrank ℂ F / (finrank ℂ (range P) : ℝ))) / (2 * H) + (3 * H / 2) * ε) *
        finrank ℂ S := by
  let V := range P
  let W := F.map V.subtype
  have sub : W ≤ V := Submodule.map_subtype_le _ F
  let α : ℝ := finrank ℂ F / (finrank ℂ V : ℝ)
  have tv : (0 : ℝ) < finrank ℂ V := by exact_mod_cast ht
  have ha : α ≤ 1 := (div_le_one tv).mpr (Nat.cast_le.mpr F.finrank_le)
  have rank : (finrank ℂ W : ℝ) = α * finrank ℂ V := by
    unfold W α
    rw [Submodule.finrank_map_subtype_eq, div_mul_cancel₀ _ tv.ne']
  let p : ℝ := Fintype.card G * (finrank ℂ S : ℝ)
  have total : (1 - ε) * p ≤ energy ρ B V := by
    unfold p energy
    rw [mul_left_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    apply sum_le_sum
    intro g _
    have full := lower unitary symm stable near g V le_rfl ⊤
      (fun x _ => mem_range_self P _)
    rw [finrank_top] at full
    linarith only [full]
  have cs : (energy ρ B W + (H - 1) * energy ρ B V) ^ 2 ≤
      ((H - 1) ^ 2 + (2 * H - 1) * α) * ((1 + ε) * p ^ 2) := by
    apply (joint unitary B W V sub (H - 1) (by linarith)).trans
    rw [rank]
    have sign : 0 ≤ 2 * H - 1 := by linarith
    have weighted := mul_le_mul_of_nonneg_left moment
      (show 0 ≤ ((H - 1) ^ 2 + (2 * H - 1) * α) * Fintype.card G by unfold α; positivity)
    unfold p
    unfold V
    linarith only [weighted]
  let mean := ((1 + (2 * H - 1) * α) / (2 * H) + (3 * H / 2 - 1) * ε) * finrank ℂ S
  have bound : energy ρ B W ≤ Fintype.card G * mean := by
    refine (Adaptive.tangent (by unfold p; positivity) ha he hh total cs).trans_eq ?_
    unfold p mean
    ring
  obtain ⟨g, -, hg⟩ : ∃ g ∈ (univ : Finset G),
      hilbertSchmidtNorm (orthoProj W ∘ₗ ρ g ∘ₗ B) ^ 2 ≤ mean :=
    exists_le_of_sum_le univ_nonempty (by rwa [sum_const, card_univ, nsmul_eq_mul])
  have step := lower unitary symm stable near g W sub (F.comap (P.rangeRestrict ∘ₗ ρ g ∘ₗ B))
    (fun _ hx => Submodule.mem_map_of_mem (f := V.subtype) hx)
  refine ⟨g, ?_⟩
  unfold mean α V at hg
  linarith only [step, hg]

end Inequality.Adaptive
end
