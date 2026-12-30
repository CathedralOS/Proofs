import WeightBounds
import WeightPlaces
import RowBasis
import Lean.Util.CollectAxioms

namespace Inequality.Ramification.Weights
open New Quadratic.Level SingleRow
attribute [local instance] Quadratic.Level.residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (Quadratic.fields cutoff))

/-- The two terminal groups have strictly larger rank than the source. -/
theorem terminal_larger : width D < rankX D (lifts D) - 1 := by
  have large : 2 ≤ lifts D := by
    obtain ⟨e, eq, _⟩ := @Data.exists_m_eq_two_pow P (Quadratic.fields cutoff) D
    unfold lifts
    rw [eq, pow_succ]
    have : 0 < (2 : ℕ) ^ e := by positivity
    omega
  have le : lifts D ≤ lifts D * (5 * targetRank D + 1) :=
    Nat.le_mul_of_pos_right (lifts D) (Nat.succ_pos (5 * targetRank D))
  unfold rankX
  omega

theorem multiplicity (τ : Label D) (s : Sym (Fin (width D)) (degree D τ)) (i : Fin (width D)) :
    (symEquiv D τ s).val i = s.toMultiset.count i := rfl

theorem thick (k a d : ℕ) (hk : 1 < k) (ha : 0 < a) (hd : 2 ≤ d) :
    k < ((k + a - 1).choose a) ^ d := by
  have le : k ≤ (k + a - 1).choose a := by
    rw [Nat.choose_symm_of_eq_add (n := k + a - 1) (a := a) (b := k - 1) (by omega)]
    have e : k.choose (k - 1) = k := by rw [Nat.choose_symm hk.le, Nat.choose_one_right]
    exact e.symm.le.trans (Nat.choose_le_choose _ (by omega))
  calc
    k = k ^ 1 := (pow_one _).symm
    _ < k ^ d := Nat.pow_lt_pow_right hk hd
    _ ≤ _ := Nat.pow_le_pow_left le _

variable (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)
include hl

/-- The faithful action in the original coefficient check has too few coordinates. -/
theorem larger_than_standard : width D < Fintype.card (Index D) := by
  rw [card_index]
  apply thick _ _ _ (width_gt_one D hl) (order_pos D)
  rw [towerDeg_eq]
  have pos : 0 < l₀ (@Data.towerExp P (Quadratic.fields cutoff) D) := by unfold l₀; positivity
  exact le_trans (show 2 ≤ 3 * l₀ (@Data.towerExp P (Quadratic.fields cutoff) D) by omega) (Nat.le_mul_of_pos_right _ (by positivity))

omit hl in
theorem single_row (τ : Label D) (h : ℕ) (small : h < width D) (ne : h ≠ 1) :
    columnCount D τ h = 0 := by
  rw [columns D τ (by rwa [rank_source]), ite_eq_right ne]

/-- Actual source tableaux have one independent minor product for each monomial. -/
theorem source_basis (τ : Label D) :
    ∃ T : Monomial D τ → Tableau (width D) (columnCount D τ),
      LinearIndependent ℂ (polynomial ∘ T) ∧
      ∀ t : Tableau (width D) (columnCount D τ),
        polynomial t ∈ Submodule.span ℂ (Set.range (polynomial ∘ T)) := by
  have one : columnCount D τ 1 = degree D τ := by simp [columnCount]
  unfold Monomial
  rw [← one]
  exact ⟨select (width_gt_one D hl), selected_basis (width_gt_one D hl) (single_row D τ)⟩

open Lean in
run_cmd do
  for name in [``columns, ``determinant_zero, ``degree_pos, ``card_index, ``index_pos,
      ``complexAt_base, ``complexAt_zeta, ``placeEquiv, ``multiplicity, ``sym_counts, ``source_basis,
      ``expansion_coeff, ``expansion, ``any_basis, ``larger_than_standard, ``terminal_larger,
      ``factorial_log, ``factorial_pinned] do
    let axs ← collectAxioms name
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Verified source weights, complex places, tableau bases, dimension and rank controls"

end Inequality.Ramification.Weights
