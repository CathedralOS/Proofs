
noncomputable section
namespace Inequality.Spread
open New Real Module Submodule LinearMap

variable {s t : ℕ} {G S V : Type}
  [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
  [AddCommGroup V] [Module ℂ V]

private theorem restricted (cut : Vec s →ₗ[ℂ] S) (inj : Function.Injective cut)
    (U : Submodule ℂ S) :
    finrank ℂ (U.comap cut) ≤ finrank ℂ U := by
  let f : U.comap cut →ₗ[ℂ] U :=
    (cut.domRestrict (U.comap cut)).codRestrict U (fun x => x.property)
  exact LinearMap.finrank_le_finrank_of_injective (f := f)
    (fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)))

abbrev gap (b : ℝ) (F : Submodule ℂ (Vec t)) : ℝ :=
  (t : ℝ) - finrank ℂ F - t / b ^ 2

-- Account for the missing dimensions at the time of choosing the next map.
-- The fixed offset in gap absorbs both errors at every step.
theorem step {b : ℝ} (hb : 2 ≤ b) (ht : 0 < t)
    (B : G → S →ₗ[ℂ] V)
    (spread : IsSpread B (3 / 2 * (8 * b ^ 2)⁻¹))
    (cut : Vec s →ₗ[ℂ] S) (inj : Function.Injective cut)
    (codim : (finrank ℂ S : ℝ) - s ≤ (b ^ 8)⁻¹ * finrank ℂ S)
    (basis : V ≃ₗ[ℂ] Vec t) (A : G → Vec s →ₗ[ℂ] Vec t)
    (ranges : ∀ g, (A g).range = (basis.toLinearMap ∘ₗ B g ∘ₗ cut).range)
    (F : Submodule ℂ (Vec t)) :
    ∃ g, gap b (F ⊔ (A g).range) ≤
      (1 - finrank ℂ S / (2 * (t : ℝ))) * gap b F := by
  obtain ⟨g, hg⟩ := spread (F.comap basis.toLinearMap)
  have hV : finrank ℂ V = t := by simpa [Vec] using basis.finrank_eq
  have hF : finrank ℂ (F.comap basis.toLinearMap) = finrank ℂ F :=
    (basis.ofSubmodule' F).finrank_eq
  rw [hF, hV] at hg
  let C := basis.toLinearMap ∘ₗ B g ∘ₗ cut
  have bound : finrank ℂ (F.comap C) ≤
      ((1 + finrank ℂ F / (t : ℝ)) / 2 + 3 / 2 * (8 * b ^ 2)⁻¹) * finrank ℂ S :=
    (Nat.cast_le.mpr (restricted cut inj ((F.comap basis.toLinearMap).comap (B g)))).trans hg
  have gain : (finrank ℂ (F ⊔ C.range : Submodule ℂ (Vec t)) : ℝ) + finrank ℂ (F.comap C) =
      finrank ℂ F + (s : ℝ) := by
    exact_mod_cast (show finrank ℂ ↥(F ⊔ C.range) + finrank ℂ (F.comap C) =
      finrank ℂ F + s by simpa [Vec] using finrank_sup_range_add_finrank_comap C F)
  have bp := two_pos.trans_le hb
  have tp : (0 : ℝ) < t := by exact_mod_cast ht
  have err : 3 / 2 * (8 * b ^ 2)⁻¹ + (b ^ 8)⁻¹ ≤ 1 / (2 * b ^ 2) := by
    field_simp
    nlinarith [show (2 : ℝ) ^ 6 ≤ b ^ 6 by gcongr]
  refine ⟨g, ?_⟩
  rw [ranges]
  change gap b (F ⊔ C.range) ≤ _
  have eq : (1 - finrank ℂ S / (2 * (t : ℝ))) * gap b F =
      gap b F - finrank ℂ S + ((1 + finrank ℂ F / (t : ℝ)) / 2 + 1 / (2 * b ^ 2)) *
        finrank ℂ S := by unfold gap; field_simp; ring
  rw [eq]
  unfold gap
  linarith only [gain, bound, codim, mul_le_mul_of_nonneg_right err
    (Nat.cast_nonneg (α := ℝ) (finrank ℂ S))]

end Inequality.Spread
end
