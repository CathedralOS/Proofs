import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace Inequality.Ramification.Contrast
open Module Finset
open scoped Classical

abbrev Away (U : Type) [One U] := {x : U // x ≠ 1}
abbrev Interior {I : Type} (U : I → Type) [∀ i, One (U i)] := ∀ i, Away (U i)

def sign {V : Type} [One V] (y : Away V) (x : V) : ℂ :=
  (if x = y.val then 1 else 0) - (if x = 1 then 1 else 0)

variable {I : Type} [Fintype I] [DecidableEq I] {U : I → Type} [∀ i, CommGroup (U i)]
    [∀ i, Fintype (U i)]

def kernel (y : Interior U) (x : ∀ i, U i) : ℂ := ∏ i, sign (y i) (x i)

omit [DecidableEq I] [∀ i, Fintype (U i)] in
theorem sample (y z : Interior U) :
    kernel y (fun i => (z i).val) = if z = y then 1 else 0 := by
  by_cases h : z = y
  · subst z
    simp [kernel, sign, (y _).property]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine prod_eq_zero (mem_univ i) ?_
    simp [sign, (z i).property, show (z i).val ≠ (y i).val from fun he => hi (Subtype.ext he)]

theorem axis (y : Interior U) (x : ∀ i, U i) (i : I) :
    ∑ u : U i, kernel y (x * Pi.mulSingle i u) = 0 := by
  let rest := ∏ j ∈ univ.erase i, sign (y j) (x j)
  have split (u : U i) :
      kernel y (x * Pi.mulSingle i u) = sign (y i) (x i * u) * rest := by
    rw [kernel, ← mul_prod_erase _ _ (mem_univ i)]
    simp only [Pi.mul_apply, Pi.mulSingle_eq_same]
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [Pi.mulSingle_eq_of_ne (mem_erase.mp hj).1, mul_one]
  simp only [split, ← sum_mul]
  have perm := Equiv.sum_comp (Equiv.mulLeft (x i)) (sign (y i))
  change (∑ u, sign (y i) (x i * u)) * rest = _
  change (∑ u, sign (y i) (x i * u)) = _ at perm
  rw [perm]
  simp [sign, sum_sub_distrib]

omit [DecidableEq I] [∀ i, Fintype (U i)] in
theorem rational (σ : ℂ ≃+* ℂ) (y : Interior U) (x : ∀ i, U i) :
    σ (kernel y x) = kernel y x := by
  simp [kernel, sign, apply_ite σ]

theorem cost (y : Interior U) :
    ∑ x : ∀ i, U i, ‖kernel y x‖ ^ 2 = (2 : ℝ) ^ Fintype.card I := by
  have local_cost (i : I) : (∑ u : U i, ‖sign (y i) u‖ ^ 2) = 2 := by
    have pairs (u : U i) : ‖sign (y i) u‖ ^ 2 =
        (if u = (y i).val then (1 : ℝ) else 0) + (if u = 1 then 1 else 0) := by
      by_cases h : u = (y i).val
      · subst u
        simp [sign, (y i).property]
      by_cases one : u = 1 <;> simp [sign, h, one, Ne.symm (y i).property]
    simp only [pairs, sum_add_distrib]
    simp [one_add_one_eq_two]
  have prod := Fintype.prod_sum (fun (i : I) (u : U i) => ‖sign (y i) u‖ ^ 2)
  simp only [kernel, norm_prod, ← Finset.prod_pow, ← prod, local_cost, prod_const, card_univ]

end Inequality.Ramification.Contrast
end
