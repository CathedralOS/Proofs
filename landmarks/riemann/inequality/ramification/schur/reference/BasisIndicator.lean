import Lib.GLn.SchurModule.WeylKernel

noncomputable section
open Matrix Finset New «GL» MvPolynomial
namespace Reference
variable {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {n : Φ → Type} [∀ τ, Fintype (n τ)] [∀ τ, DecidableEq (n τ)]
    {κ : Φ → ℕ → ℕ}

def Single {m : Type} (p : MatrixPoly m ℂ) : Prop :=
  ∃ d, p = monomial d 1

theorem single_prod {ι m : Type} (s : Finset ι) (p : ι → MatrixPoly m ℂ)
    (hp : ∀ i, Single (p i)) : Single (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨d, h⟩ := hp i
    obtain ⟨e, k⟩ := ih
    exact ⟨d + e, by rw [prod_insert hi, h, k, monomial_mul_monomial, one_mul]⟩

variable (row : ∀ τ, ∀ h < rankAt n τ, h ≠ 1 → κ τ h = 0)
include row

omit [DecidableEq Φ] [∀ τ, DecidableEq (n τ)] in
theorem single_family (T : ∀ τ, Tableau (n τ) (rankAt n τ) (κ τ)) :
    Single (∏ τ, tableauPoly (m := Σ τ, n τ) ℂ (Sigma.mk τ) (T τ)) := by
  apply single_prod
  intro τ
  unfold tableauPoly
  apply single_prod
  intro h
  apply single_prod
  intro j
  have h1 : h.val = 1 := by
    by_contra ne
    exact Nat.not_lt_zero j.val (row τ h h.isLt ne ▸ j.isLt)
  have lt : 1 < rankAt n τ := h1 ▸ h.isLt
  have id : h = (⟨1, lt⟩ : Fin (rankAt n τ)) := Fin.ext h1
  subst h
  unfold minor
  simp only [Matrix.det_fin_one]
  simp only [Matrix.of_apply]
  exact ⟨_, rfl⟩

omit row in
theorem basis_injective : Function.Injective (nablaBasis ℂ n κ) := by
  classical
  intro i j eq
  let delta (i : WeylIndexFamily n κ) := fun t => if t = i then (1 : ℂ) else 0
  have apply_delta (t : WeylIndexFamily n κ) :
      nablaCombination κ (delta t) = nablaBasis ℂ n κ t := by
    simp [delta, Fintype.linearCombination_apply, ite_smul]
  have same : delta i = delta j := nablaCombination_injective (by rw [apply_delta, apply_delta, eq])
  by_contra ne
  have bad := congrFun same i
  simp [delta, ne] at bad

open scoped Classical in
theorem entry (T : ColumnFilling n κ) (i : WeylIndexFamily n κ) :
    fillingMatrixOver ℂ n κ T i =
      if fillingPoly ℂ T = nablaBasis ℂ n κ i then 1 else 0 := by
  classical
  obtain ⟨d, hd⟩ := single_family row (fun τ => (i τ).val)
  change nablaBasis ℂ n κ i = monomial d 1 at hd
  let c := fillingMatrixOver ℂ n κ T
  have sum : ∑ j, c j • nablaBasis ℂ n κ j = fillingPoly ℂ T := by
    simpa only [Fintype.linearCombination_apply] using
      (nablaCombination_fillingMatrixOver (R := ℂ) T)
  have hit := congrArg (lcoeff ℂ d) sum
  rw [map_sum, sum_eq_single_of_mem i (mem_univ _)] at hit
  · obtain ⟨e, he⟩ := single_family row (fillingRows T)
    change fillingPoly ℂ T = monomial e 1 at he
    rw [map_smul, hd, he] at hit
    simp only [lcoeff_apply, coeff_monomial, eq_self, ite_true, smul_eq_mul, mul_one] at hit
    rw [hd, he]
    by_cases same : e = d
    · subst e
      simpa [c] using hit
    · have ne : monomial e (1 : ℂ) ≠ monomial d 1 := by
        intro h
        have bad := congrArg (lcoeff ℂ d) h
        simp [coeff_monomial, same] at bad
      simpa [c, ne, same, Ne.symm same] using hit
  · intro j _ ne
    obtain ⟨e, he⟩ := single_family row (fun τ => (j τ).val)
    change nablaBasis ℂ n κ j = monomial e 1 at he
    have different : e ≠ d := fun h => ne (basis_injective (he.trans (h ▸ hd.symm)))
    rw [map_smul, he]
    simp [coeff_monomial, different]

end Reference
end
