import LocalGauge

noncomputable section
namespace Inequality.Ramification.Localize
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
open _root_.Inequality.Ramification.Symmetric
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

open Frames

theorem central (w : Place D) (n : ℕ) :
    localMatrix D w ((n : A D) • (1 : Mat D (A D))) =
      (n : Completion D w) ^ totalDegree D • (1 : Matrix _ _ _) := by
  have eq : ((n : E D) • (1 : Mat D (E D))).map (embed D) =
      (n : A D) • (1 : Mat D (A D)) := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j <;> simp [h]
  rw [← eq, local_field, arithmetic_scale, central_nat, frame_one]
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [h]

theorem local_apply (w : Place D) {Z : Mat D (A D)} (inside : Integral Z)
    {v : BasisIndex D → Completion D w} (h : ∀ i, v i ∈ w.adicCompletionIntegers (E D))
    (s : BasisIndex D) :
    (localMatrix D w Z *ᵥ v) s ∈ w.adicCompletionIntegers (E D) := by
  apply (w.adicCompletionIntegers (E D)).sum_mem
  intro t _
  exact (w.adicCompletionIntegers (E D)).mul_mem _ _ (local_integral D w inside s t) (h t)

/-- Apply the integral matrix of nX to the already integral gauged value.
    The two transformations cancel, leaving the central weight of n. -/
theorem local_clear {n : ℕ} {X : Ambient D} (clear : Clears (n : O D) X.val)
    {v : BasisIndex D → E D} {w : Place D} (integral : IntegralAt D X v w)
    (s : BasisIndex D) :
    algebraMap (E D) (Completion D w) ((n : E D) ^ totalDegree D * v s) ∈
      w.adicCompletionIntegers (E D) := by
  have inside : Integral ((n : A D) • X.val) := by
    intro i j
    have h := clear i j
    change embed D (n : E D) * X.val i j ∈ integers (E D) at h
    rw [map_natCast] at h
    exact h
  have inv : X.val * (X⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel X)
  have h := local_apply D w inside integral s
  rw [Matrix.mulVec_mulVec, ← local_mul, Matrix.smul_mul, inv, central,
    Matrix.smul_mulVec, Matrix.one_mulVec] at h
  rw [map_mul, map_pow, map_natCast]
  exact h

theorem gauge_integral {f : SourceForms D hl} (h : GaugeIntegral D hl f) :
    IntegralForm D hl f := by
  intro n X clear
  obtain ⟨v, value, localValues⟩ := h X
  have all (s : BasisIndex D) : ∃ a : O D, (n : E D) ^ totalDegree D * v s = a.val :=
    (diagonal_iff (E D) _).mp fun w => local_clear D clear (localValues w) s
  choose a ha using all
  refine ⟨a, ?_⟩
  change normalized D (liftInteger D ∘ a) = _
  rw [value, ← map_smul]
  apply congrArg (normalized D)
  funext s
  change fixedLift D (a s).val = (n : ℂ) ^ totalDegree D * fixedLift D (v s)
  rw [← ha, map_mul, map_pow, map_natCast]

end Inequality.Ramification.Localize
end
