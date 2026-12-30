/-
Adapted from grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
New/UpperBound/Objects/Weights.lean and New/Spanning/Unfolding/FillingAdmissible.lean
in grh/src, Apache-2.0 (see LICENSE). Here the rank is specialized to
the source and the dimension is computed across all places.
-/
import FormDimension
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

noncomputable section
namespace Inequality.Ramification.Weights
open New Quadratic.Level Finset
attribute [local instance] Quadratic.Level.residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (Quadratic.fields cutoff))

abbrev Label := @Data.Φ (Quadratic.fields cutoff) P D
abbrev active := @Data.aPlaces (Quadratic.fields cutoff) P D
abbrev longOrder := @Data.a (Quadratic.fields cutoff) P D
abbrev lifts := @Data.m P (Quadratic.fields cutoff) D
abbrev targetRank := @Data.r P (Quadratic.fields cutoff) D

def degree (τ : Label D) : ℕ := if τ ∈ active D then longOrder D else 0

def rankX (j : ℕ) : ℕ := width D + j * (5 * targetRank D + 1)

theorem rank_source : rankX D 0 = width D := by simp [rankX]

def liftWeight (j : ℕ) (τ : Label D) : ℕ :=
  @Data.weight P (Quadratic.fields cutoff) D τ + (2 * j + 1) * targetRank D ^ 8

def lastEntry (j : ℕ) (τ : Label D) : ℤ :=
  if j = 0 then 0 else (rankX D (j - 1) / 2 - liftWeight D j τ : ℤ)

def columnCount (τ : Label D) (h : ℕ) : ℕ :=
  if h = 1 then degree D τ
  else if h = width D then liftWeight D 1 τ - (width D + 5 * targetRank D + 1) / 2
  else if width D < h ∧ 5 * targetRank D + 1 ∣ h - width D then
    2 * targetRank D ^ 8 - (5 * targetRank D + 1)
  else 0

theorem determinant_zero (τ : Label D) : lastEntry D 0 τ = 0 := by simp [lastEntry]

/-- No columns above height one occur in the source rank. -/
theorem columns (τ : Label D) {h : ℕ} (small : h < rankX D 0) :
    columnCount D τ h = if h = 1 then degree D τ else 0 := by
  rw [rank_source] at small
  simp [columnCount, small.ne, small.not_gt]

theorem width_gt_one (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D) :
    1 < width D := by
  let _ := Quadratic.fields cutoff
  have mpos : 0 < D.m := by
    obtain ⟨e, eq, _⟩ := D.exists_m_eq_two_pow
    rw [eq]
    positivity
  have twice := (Inequality.Adic.Ratios.scales D hl).2.1
  change 1 < D.r + 1 - D.m
  omega

theorem order_pos : 0 < longOrder D :=
  Nat.cast_pos.mp (@Data.a_pos (Quadratic.fields cutoff) P D)

theorem degree_pos (τ : Label D) : 0 < degree D τ ↔ τ ∈ active D := by
  by_cases h : τ ∈ active D <;> simp [degree, h, order_pos D]

abbrev Monomial (τ : Label D) :=
  ↥((univ : Finset (Fin (width D))).finsuppAntidiag (degree D τ))

abbrev Index := (τ : Label D) → Monomial D τ

/-- The multiplicities of letters in a symmetric tensor give its monomial. -/
def symEquiv (τ : Label D) :
    Sym (Fin (width D)) (degree D τ) ≃ Monomial D τ :=
  (Sym.equivNatSum _ _).trans (Equiv.subtypeEquivRight fun f => by
    rw [mem_finsuppAntidiag']
    exact (and_iff_left (subset_univ _)).symm)

theorem card_monomial (τ : Label D) : Fintype.card (Monomial D τ) =
    (width D + degree D τ - 1).choose (degree D τ) := by
  unfold Monomial
  rw [Fintype.card_coe, card_finsuppAntidiag_nat_eq_choose, card_univ,
    Fintype.card_fin]

theorem card_active : (active D).card = towerDeg (@Data.towerExp P (Quadratic.fields cutoff) D) :=
  @Data.card_aPlaces (Quadratic.fields cutoff) P D

theorem card_index : Fintype.card (Index D) =
    ((width D + longOrder D - 1).choose (longOrder D)) ^
      towerDeg (@Data.towerExp P (Quadratic.fields cutoff) D) := by
  let N := (width D + longOrder D - 1).choose (longOrder D)
  have each (τ : Label D) : Fintype.card (Monomial D τ) = if τ ∈ active D then N else 1 := by
    rw [card_monomial]
    by_cases mem : τ ∈ active D <;> simp [degree, mem, N]
  unfold Index
  rw [Fintype.card_pi]
  simp_rw [each]
  rw [← prod_filter, show univ.filter (· ∈ active D) = active D by ext; simp, prod_const, card_active]

theorem index_pos (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D) :
    0 < Fintype.card (Index D) := by
  rw [card_index]
  have rank := width_gt_one D hl
  exact pow_pos (Nat.choose_pos (by omega)) _

end Inequality.Ramification.Weights
