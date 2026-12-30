import RankBound

noncomputable section
namespace Inequality.Ramification.Balanced
open Module

variable {S : Type} [AddCommGroup S] [Module ℂ S]

variable {O : Type} [CommRing O]
  (σ : O →+* ℂ) (M : AddSubgroup S) (W : Submodule ℂ S)

def project : M →ₗ[ℤ] S ⧸ W :=
  (W.mkQ.toAddMonoidHom.comp M.subtype).toIntLinearMap

theorem projection_closed (keep : ClosedUnder σ M) :
    ClosedUnder σ (project M W).range.toAddSubgroup := by
  rintro a _ ⟨x, rfl⟩
  exact ⟨⟨σ a • x.val, keep a _ x.property⟩, map_smul W.mkQ _ _⟩

theorem projection_spans (full : Submodule.span ℂ (M : Set S) = ⊤) :
    Submodule.span ℂ ((project M W).range.toAddSubgroup : Set (S ⧸ W)) = ⊤ := by
  have eq : ((project M W).range.toAddSubgroup : Set (S ⧸ W)) = W.mkQ '' (M : Set S) := by
    ext
    exact ⟨by rintro ⟨x, rfl⟩; exact ⟨x.val, x.property, rfl⟩,
      by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩
  rw [eq, ← Submodule.map_span, full, Submodule.map_top, Submodule.range_mkQ]

variable [Module.Finite ℤ M]

theorem projection_bound :
    finrank ℤ (project M W).range + finrank ℤ (part M W) ≤ finrank ℤ M := by
  let f := project M W
  let into : part M W →+ f.ker :=
    { toFun x := ⟨includePart M W x, (Submodule.Quotient.mk_eq_zero W).mpr x.property.2⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  have inject : Function.Injective into := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : f.ker => z.val.val) h)
  have b := finrank_quotient_add_finrank_le f.ker
  rw [f.quotKerEquivRange.finrank_eq] at b
  exact le_trans (Nat.add_le_add_left
    (LinearMap.finrank_le_finrank_of_injective (f := into.toIntLinearMap) inject) _) b

/-- The integral part and the quotient each have a complex independent
    family over the coefficient ring. Their lower bounds use the full rank. -/
theorem part_rank [Module.Free ℤ O] [Module.Finite ℤ O] [FiniteDimensional ℂ S] (inj : Function.Injective σ)
    (keep : ClosedUnder σ M) (full : Submodule.span ℂ (M : Set S) = ⊤)
    (rank : finrank ℤ M = finrank ℂ S * finrank ℤ O)
    (span : Submodule.span ℂ (part M W : Set S) = W) :
    finrank ℤ (part M W) = finrank ℂ W * finrank ℤ O := by
  have := part_finite M W
  have upper := projection_bound M W
  have lower := span_rank_bound σ _ inj (part_closed σ M W keep)
  rw [span] at lower
  have : Module.Finite ℤ (project M W).range.toAddSubgroup :=
    inferInstanceAs (Module.Finite ℤ (project M W).range)
  have other := span_rank_bound σ _ inj (projection_closed σ M W keep)
  rw [projection_spans M W full, finrank_top] at other
  change finrank ℂ (S ⧸ W) * finrank ℤ O ≤ finrank ℤ (project M W).range at other
  rw [rank, ← W.finrank_quotient_add_finrank, Nat.add_mul] at upper
  exact le_antisymm (Nat.le_of_add_le_add_left
    (le_trans (Nat.add_le_add_right other _) upper)) lower

end Inequality.Ramification.Balanced
end
