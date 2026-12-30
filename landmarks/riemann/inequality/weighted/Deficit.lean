import Preimage

noncomputable section
namespace Inequality.Weighted
open New Real Module Submodule LinearMap Spread

-- Use the original accuracy b for the moments and only the lower
-- selection accuracy B for the fixed offset in the dimension deficit.
theorem step {s t : ℕ} {W : System s t} [Group W.G] [Fintype W.G] {S T : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    {b B : ℝ} (hb : 2 ≤ b) (hB : 0 < B) (space : 1000000 * B ^ 2 ≤ b ^ 2)
    (ht : 0 < t) (w : Witness W b S T) (F : Submodule ℂ (Vec t)) :
    ∃ g, gap B (F ⊔ (W.maps g).range) ≤
      (1 - 999999 / 1000000 * finrank ℂ S / (t : ℝ)) * gap B F := by
  let U := F.comap w.basis.toLinearMap
  have hF : finrank ℂ U = finrank ℂ F := (w.basis.ofSubmodule' F).finrank_eq
  have hV : finrank ℂ (range w.pr) = t := by simpa [Vec] using w.basis.finrank_eq
  obtain ⟨g, hg⟩ := preimage w.unitary w.symmetric w.commutes w.positive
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
  have err : 750000 * (8 * b ^ 2)⁻¹ + (b ^ 8)⁻¹ ≤ 999999 / 1000000 / B ^ 2 := by
    have small : (b ^ 8)⁻¹ ≤ (b ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))
    refine (add_le_add le_rfl small).trans ?_
    field_simp
    linarith only [space, sq_nonneg B]
  refine ⟨g, ?_⟩
  rw [w.ranges]
  change gap B (F ⊔ C.range) ≤ _
  have identity : (1 - 999999 / 1000000 * finrank ℂ S / (t : ℝ)) * gap B F =
      gap B F - finrank ℂ S +
        ((1 + 999999 * (finrank ℂ F / (t : ℝ))) / 1000000 + 999999 / 1000000 / B ^ 2) *
          finrank ℂ S := by unfold gap; field_simp; ring
  rw [identity]
  unfold gap
  linarith only [gain, bound, w.codim, mul_le_mul_of_nonneg_right err
    (Nat.cast_nonneg (α := ℝ) (finrank ℂ S))]

end Inequality.Weighted
end
