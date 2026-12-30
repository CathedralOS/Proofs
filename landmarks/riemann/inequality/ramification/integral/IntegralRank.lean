import IntegralModule

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

abbrev FormEntries := (standardLevel D hl).Points → BasisIndex D → O D

variable {r : ℕ} (R : Representatives (standard D) hl (r : O D))

def sectionEval := evaluateAt (L := standardLevel D hl) (sourceAction D) R.rep R.projection

/-- Every tuple of integral coordinates yields a form after the same scaling. -/
def buildForm : FormEntries D hl →+ integralForms D hl where
  toFun v := ⟨_, from_representatives D hl R
    ((sectionEval D hl R).symm (fun c => integralVector D (v c))) (by
      intro c
      exact ⟨v c, (congrFun ((sectionEval D hl R).apply_symm_apply
        (fun j => integralVector D (v j))) c).symm⟩)⟩
  map_zero' := by
    apply Subtype.ext
    change (r : ℂ) ^ totalDegree D • (sectionEval D hl R).symm
      (fun c => integralVector D ((0 : FormEntries D hl) c)) = 0
    have zero : (fun c => integralVector D ((0 : FormEntries D hl) c)) = 0 :=
      funext fun _ => map_zero _
    rw [zero, map_zero, smul_zero]
  map_add' v w := by
    apply Subtype.ext
    have add : (fun c => integralVector D ((v + w) c)) =
        (fun c => integralVector D (v c)) + (fun c => integralVector D (w c)) :=
      funext fun c => map_add (integralVector D) _ _
    exact (congrArg ((r : ℂ) ^ totalDegree D • ·)
      ((congrArg (sectionEval D hl R).symm add).trans (map_add _ _ _))).trans (smul_add _ _ _)

theorem build_injective (hr : 0 < r) : Function.Injective (buildForm D hl R) := by
  intro v w eq
  have h : (r : ℂ) ^ totalDegree D •
      (sectionEval D hl R).symm (fun c => integralVector D (v c)) =
      (r : ℂ) ^ totalDegree D • (sectionEval D hl R).symm (fun c => integralVector D (w c)) :=
    congrArg Subtype.val eq
  have same := (sectionEval D hl R).symm.injective
    (smul_right_injective _ (pow_ne_zero (totalDegree D)
      (Nat.cast_ne_zero.mpr hr.ne' : (r : ℂ) ≠ 0)) h)
  exact funext fun c => integral_injective D (congrFun same c)

/-- Full rank over the ring of integers, measured over ℤ. -/
theorem integral_rank :
    Module.finrank ℤ (integralForms D hl) =
      Module.finrank ℂ (SourceForms D hl) * Module.finrank ℚ (E D) := by
  obtain ⟨n, hn, h⟩ := Grid.uniform D hl
  let reps := representatives D hl h
  let _ : Finite (standardLevel D hl).Points := Grid.finite D hl
  let _ := Fintype.ofFinite (standardLevel D hl).Points
  have fin := (integral_free D hl).1
  have rank : Module.finrank ℤ (integralForms D hl) = Module.finrank ℤ (FormEntries D hl) :=
    le_antisymm
      (LinearMap.finrank_le_finrank_of_injective
        (f := (recordForm D hl reps).toIntLinearMap) (record_injective D hl reps hn))
      (LinearMap.finrank_le_finrank_of_injective
        (f := (buildForm D hl reps).toIntLinearMap) (build_injective D hl reps hn))
  rw [rank]
  have dim : Module.finrank ℂ (SourceForms D hl) =
      Nat.card (standardLevel D hl).Points * Fintype.card (Index D) :=
    Coefficients.dimension D hl (sourceAction D)
  unfold FormEntries
  rw [dim, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    RingOfIntegers.rank, Nat.card_eq_fintype_card, Fintype.card_congr (enumerate D).symm,
    Fintype.card_fin, Nat.mul_assoc]

end Inequality.Ramification.Symmetric
end
