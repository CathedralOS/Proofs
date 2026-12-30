import IntegralSpan

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

/-- The additive group defined by all denominator tests. -/
def integralForms : AddSubgroup (SourceForms D hl) where
  carrier := {f | IntegralForm D hl f}
  zero_mem' := by
    intro n X _
    change (n : ℂ) ^ totalDegree D • (0 : Vec (Fintype.card (Index D))) ∈ Set.range (integralVector D)
    rw [smul_zero]
    exact ⟨0, map_zero _⟩
  add_mem' {f h} a b := by
    intro n X clear
    change (n : ℂ) ^ totalDegree D • (f.val X + h.val X) ∈ Set.range (integralVector D)
    rw [smul_add]
    exact (integralVector D).range.add_mem (a n X clear) (b n X clear)
  neg_mem' {f} a := by
    intro n X clear
    change (n : ℂ) ^ totalDegree D • -f.val X ∈ Set.range (integralVector D)
    rw [smul_neg]
    exact (integralVector D).range.neg_mem (a n X clear)

theorem integral_smul (a : O D) {f : SourceForms D hl} (mem : IntegralForm D hl f) :
    IntegralForm D hl (liftInteger D a • f) := by
  intro n X clear
  obtain ⟨v, eq⟩ := mem n X clear
  change (n : ℂ) ^ totalDegree D • liftInteger D a • f.val X ∈ Set.range (integralVector D)
  rw [smul_comm, ← eq]
  refine ⟨a • v, ?_⟩
  change normalized D (liftInteger D ∘ (a • v)) =
    liftInteger D a • normalized D (liftInteger D ∘ v)
  rw [← map_smul]
  exact congrArg (normalized D) (funext fun i => map_mul (liftInteger D) a (v i))

open Residues in
theorem scalar_stable (u : UnitsAt (residue D)) (f : SourceForms D hl) :
    let R := ((standard D).scaling (supported D) hl).reduction hl
    IntegralForm D hl (R.onForms (sourceAction D) u f) ↔ IntegralForm D hl f := by
  let R := ((standard D).scaling (supported D) hl).reduction hl
  let Y := R.scalar (R.lift u)
  have mem : Y ∈ (standard D).chosen := R.inside (R.lift u)
  constructor
  · apply right_stable D hl ((standard D).chosen.inv_mem mem)
    intro X
    change f.val X = f.val (X * Y⁻¹ * Y)
    rw [inv_mul_cancel_right]
  · exact right_stable D hl mem (fun _ => rfl)

variable {r : ℕ} (R : Representatives (standard D) hl (r : O D))

def recordAt (f : integralForms D hl) (c : (standardLevel D hl).Points) :=
  (f.property r (R.rep c) (R.forward c)).choose

theorem recordAt_eq (f : integralForms D hl) (c : (standardLevel D hl).Points) :
    integralVector D (recordAt D hl R f c) = (r : ℂ) ^ totalDegree D • f.val.val (R.rep c) :=
  (f.property r (R.rep c) (R.forward c)).choose_spec

theorem record_add (f h : integralForms D hl) :
    recordAt D hl R (f + h) = recordAt D hl R f + recordAt D hl R h := by
  funext c
  apply integral_injective D
  rw [Pi.add_apply, map_add (integralVector D), recordAt_eq, recordAt_eq, recordAt_eq]
  change (r : ℂ) ^ totalDegree D • (f.val.val (R.rep c) + h.val.val (R.rep c)) = _
  rw [smul_add]

/-- Evaluate at the bounded representatives and record the unique
    integral coordinate tuple after multiplication by r^totalDegree. -/
def recordForm : integralForms D hl →+
    ((standardLevel D hl).Points → BasisIndex D → O D) where
  toFun := recordAt D hl R
  map_zero' := by
    funext c
    apply integral_injective D
    rw [Pi.zero_apply, map_zero, recordAt_eq]
    exact smul_zero _
  map_add' f h := record_add D hl R f h

theorem record_injective (hr : 0 < r) : Function.Injective (recordForm D hl R) := by
  intro f h eq
  apply Subtype.ext
  apply (evaluateAt (L := standardLevel D hl) (sourceAction D) R.rep R.projection).injective
  funext c
  have e := congrArg (integralVector D)
    (show recordAt D hl R f c = recordAt D hl R h c from congrFun eq c)
  rw [recordAt_eq, recordAt_eq] at e
  exact smul_right_injective _ (pow_ne_zero (totalDegree D)
    (Nat.cast_ne_zero.mpr hr.ne' : (r : ℂ) ≠ 0)) e

theorem integral_free :
    Module.Finite ℤ (integralForms D hl) ∧ Module.Free ℤ (integralForms D hl) := by
  obtain ⟨n, hn, h⟩ := Grid.uniform D hl
  let reps := representatives D hl h
  let F := (recordForm D hl reps).toIntLinearMap
  have inject : Function.Injective F := record_injective D hl reps hn
  let _ : Finite (standardLevel D hl).Points := Grid.finite D hl
  let _ := Fintype.ofFinite (standardLevel D hl).Points
  have fin : Module.Finite ℤ (integralForms D hl) := Module.Finite.of_injective F inject
  have free : Module.IsTorsionFree ℤ (integralForms D hl) :=
    inject.moduleIsTorsionFree F (map_smul F)
  exact ⟨fin, inferInstance⟩

end Inequality.Ramification.Symmetric
end
