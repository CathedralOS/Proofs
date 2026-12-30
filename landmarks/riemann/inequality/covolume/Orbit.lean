noncomputable section
namespace Inequality.Covolume
open New Real Finset Algebra IntermediateField AdjoinSimple Module

-- A transcendental element can be sent to all its integer translates.
theorem algebraic {x : ℂ} {b : ℝ} (bound : ∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ b) :
    IsAlgebraic ℚ x := by
  by_contra hx
  obtain ⟨n, hn⟩ := exists_nat_gt (b + ‖x‖)
  have hy : ¬ IsAlgebraic ℚ (x + n) := by
    intro h
    exact hx (by simpa using (h.isIntegral.sub (isIntegral_natCast (R := ℚ) n)).isAlgebraic)
  have : Countable (Polynomial ℚ) := (Polynomial.basisMonomials ℚ).repr.injective.countable
  rw [isAlgebraic_iff_not_injective, not_not] at hx hy
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂ ≃+* ℂ, ∀ P : Polynomial ℚ,
      σ (Polynomial.aeval x P) = Polynomial.aeval (x + n) P :=
    exists_ringEquiv_extend rfl _ _ hx hy
  have eq : σ x = x + n := by simpa using hσ .X
  apply hn.not_ge
  have h := norm_sub_le (σ x) x
  simpa [eq] using h.trans (add_le_add_left (bound σ) ‖x‖)

-- The same rational norm works at infinity and at every finite place.
theorem rational_product {x : ℂ} (hx : x ≠ 0) (alg : IsAlgebraic ℚ x) :
    ∃ (q : ℚ) (n : ℕ) (σ : Fin n → ℂ ≃+* ℂ), q ≠ 0 ∧ 0 < n ∧
      (q : ℂ) = ∏ i, σ i x := by
  classical
  have : NumberField ℚ⟮x⟯ := { to_finiteDimensional := adjoin.finiteDimensional alg.isIntegral }
  let K := ℚ⟮x⟯
  have : Countable K := (Module.finBasis ℚ ℚ⟮x⟯).repr.injective.countable
  let J := K →ₐ[ℚ] ℂ
  have ext (f : J) : ∃ σ : ℂ ≃+* ℂ, ∀ a : K, σ a = f a :=
    exists_ringEquiv_extend rfl K.val.toRingHom f Subtype.val_injective f.injective
  choose σ hσ using ext
  let e := (Fintype.equivFin J).symm
  refine ⟨Algebra.norm ℚ (gen ℚ x), Fintype.card J, σ ∘ e,
    norm_ne_zero_iff.2 (by simpa [Subtype.ext_iff] using hx), ?_, ?_⟩
  · exact Fintype.card_pos_iff.mpr ⟨K.val⟩
  · change algebraMap ℚ ℂ (Algebra.norm ℚ (gen ℚ x)) = _
    rw [norm_eq_prod_embeddings]
    symm
    exact Fintype.prod_equiv e _ _ fun i => hσ (e i) (gen ℚ x)

end Inequality.Covolume
end
