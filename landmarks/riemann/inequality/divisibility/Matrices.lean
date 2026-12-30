noncomputable section
namespace Inequality.Divisibility
open Real Finset Matrix

variable {t l : ℕ} {p : Place t l}
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {a b : ℝ}

theorem Place.Carries.reindex {y : I → Vec t} (e : J ≃ I)
    (h : p.Carries (y ∘ e) a) : p.Carries y a := by
  obtain ⟨m, hd, hx⟩ := h
  refine ⟨m.submatrix e.symm e.symm, by simpa using hd, fun i => ?_⟩
  simpa [← e.sum_comp] using hx (e.symm i)

theorem Place.Carries.blocks {x : I → Vec t} {y : J → Vec t}
    (h : p.Carries x a) (k : p.Carries y b) : p.Carries (Sum.elim x y) (a + b) := by
  obtain ⟨m, hm, hx⟩ := h
  obtain ⟨n, hn, hy⟩ := k
  refine ⟨fromBlocks m 0 0 n, ?_, ?_⟩
  · have pos : (0 : ℝ) < l := by exact_mod_cast p.prime.pos
    rw [det_fromBlocks_zero₂₁, neg_add, rpow_add pos, Subring.coe_mul, map_mul]
    exact mul_le_mul hm hn (by positivity) (p.nonneg _)
  · rintro (i | i)
    · simpa using hx i
    · simpa using hy i

-- A matrix interpretation of both structural rules of Inequality.Places.
def places {P : Type} (prime : P → ℕ) (localRing : ∀ i, Place t (prime i)) :
    Places (Vec t) where
  Place := P
  prime := prime
  isPrime i := (localRing i).prime
  carries {I} i y a := ∀ [Fintype I] [DecidableEq I], (localRing i).Carries y a
  empty i y := by
    intro _ _
    exact ⟨1, by simp, isEmptyElim⟩
  block i y pred a b left right := by
    classical
    intro _ _
    apply Place.Carries.reindex (Equiv.sumCompl pred)
    rw [← Sum.elim_comp_inl_inr (y ∘ Equiv.sumCompl pred)]
    exact Place.Carries.blocks left right

end Inequality.Divisibility
end
