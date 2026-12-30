import Minmax
import AffineVariation

namespace Poincare.Width.Minmax
open Filter Set
open scoped Topology
noncomputable section
universe u

variable {K : Type} {w v c d : ℝ}
  (P : Presentation.{u} K w) (Q : Presentation.{u} K v)

structure Uniform where
  budget : ℝ
  family : P.Family
  bound : ∀ k, P.area family k ≤ budget

/-- Replace each family by the set of its uniform bounds. -/
def Presentation.bounds [Nonempty K] : Presentation.{u} Unit w where
  Family := Uniform P
  area z _ := z.budget
  nonnegative := by
    rintro ⟨z, a, ha⟩ _
    obtain ⟨k⟩ := ‹Nonempty K›
    exact (P.nonnegative a k).trans (ha k)
  value := by
    constructor
    · rintro z ⟨y, h⟩
      exact (P.value.1 ⟨y.family, y.bound⟩).trans (h ())
    · intro z low
      refine P.value.2 ?_
      rintro y ⟨a, ha⟩
      exact low ⟨⟨y, a, ha⟩, fun _ => le_rfl⟩

/-- Essential families have a long loop. Short loops have bounded filling
    area. Deformation gives either a short loop or an affine estimate. -/
def Ramps (c d : ℝ) : Prop :=
  ∃ (length : Q.Family → K → ℝ) (σ C : ℝ), 0 < σ ∧ 0 ≤ C ∧
    (∀ b, ∃ k, σ ≤ length b k) ∧
    (∀ ℓ, 0 < ℓ → ℓ ≤ σ → ∀ b k, length b k < ℓ → Q.area b k ≤ C * ℓ^2) ∧
    ∀ ε > (0 : ℝ), ∀ ℓ > (0 : ℝ), ∀ a, ∃ b, ∀ k, length b k < ℓ ∨
      Q.area b k ≤ c * P.area a k + d + ε

theorem truncate [Nonempty K] (hc : 0 ≤ c) (h : Ramps P Q c d) : Deforms P.bounds Q.bounds c d := by
  obtain ⟨length, σ, C, pos, nonneg, long, short, deform⟩ := h
  intro η hη input
  obtain ⟨z, a, bound⟩ := input
  let ε := η / 2
  let ℓ := min σ (min 1 (ε / (C + 1)))
  have he : 0 < ε := by unfold ε; positivity
  have hl : 0 < ℓ := by unfold ℓ; positivity
  have small : ℓ ≤ σ := min_le_left _ _
  have one : ℓ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have budget : ℓ * (C + 1) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have cheap : C * ℓ^2 ≤ ε := by
    have square : ℓ^2 ≤ ℓ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left square nonneg]
  obtain ⟨b, split⟩ := deform ε he ℓ hl a
  have high (k : K) (large : ℓ ≤ length b k) : Q.area b k ≤ c * z + d + ε := by
    refine ((split k).resolve_left large.not_gt).trans ?_
    linarith [mul_le_mul_of_nonneg_left (bound k) hc]
  obtain ⟨j, hj⟩ := long b
  have floor := (Q.nonnegative b j).trans (high j (small.trans hj))
  have all : ∀ k, Q.area b k ≤ c * z + d + η := by
    intro k
    rcases lt_or_ge (length b k) ℓ with low | large
    · have tiny := (short ℓ hl small b k low).trans cheap
      unfold ε at *
      linarith
    · have normal := high k large
      unfold ε at *
      linarith
  exact ⟨⟨_, b, all⟩, fun _ => le_rfl⟩

theorem rate [Nonempty K] {w : ℝ → ℝ} (P : ∀ s, Presentation.{u} K (w s))
    {t T : ℝ} {ρ : ℝ → ℝ} (after : t < T) (cont : ContinuousOn ρ (Icc t T))
    (move : ∀ᶠ s in 𝓝[>] t,
      Ramps (P t) (P s) (Affine.linear ρ t s) (Affine.offset ρ t s)) :
    Variation (fun s => (P s).bounds) t (ρ t) := by
  obtain ⟨unit, zero, linear, shift⟩ := Affine.coefficients after cont
  refine ⟨_, _, unit, zero, linear, shift, ?_⟩
  filter_upwards [move] with s hs using truncate _ _ (Affine.positive _ _ _).le hs

/-- Short loops alone do not force an area drop. In a null family whose
    only loop has length and area zero, the first alternative is automatic
    even for a strictly negative affine target. -/
theorem long_needed :
    (∀ ε ℓ : ℝ, 0 < ε → 0 < ℓ → (0:ℝ) < ℓ ∨ 0 ≤ 0 - 1 + ε) ∧
    ¬ (0:ℝ) ≤ 0 - 1 := by
  exact ⟨fun _ _ _ pos => Or.inl pos, by norm_num⟩

end

open Lean in
run_cmd do
  for n in [``truncate, ``rate, ``long_needed] do
    unless (← collectAxioms n).all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axiom in {n}"
  let some body := (← getConstInfo ``rate).value? (allowOpaque := true)
    | throwError "Missing variation proof"
  for name in [``Affine.coefficients, ``truncate] do
    unless body.getUsedConstantsAsSet.contains name do
      throwError "Variation proof no longer uses {name}"

end Poincare.Width.Minmax
