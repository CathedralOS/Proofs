import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix

variable {I : Type} [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]

def tensor (A : ∀ i, Matrix (V i) (V i) ℂ) :
    Matrix (∀ i, V i) (∀ i, V i) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

theorem tensor_mul [DecidableEq I] (A B : ∀ i, Matrix (V i) (V i) ℂ) :
    tensor (fun i => A i * B i) = tensor A * tensor B := by
  ext x y
  simp only [tensor, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

omit [∀ i, Fintype (V i)] in
theorem tensor_adjoint (A : ∀ i, Matrix (V i) (V i) ℂ) :
    tensor (fun i => (A i)ᴴ) = (tensor A)ᴴ := by
  ext x y
  simp [tensor, star_prod]

variable [DecidableEq I] [∀ i, DecidableEq (V i)]

omit [∀ i, Fintype (V i)] [DecidableEq I] in
theorem tensor_one :
    tensor (fun i => (1 : Matrix (V i) (V i) ℂ)) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [tensor]
  obtain ⟨i, ne⟩ := Function.ne_iff.mp h
  rw [Matrix.one_apply_ne h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne ne)

def productAction {G : Type} [Group G]
    (ρ : ∀ i, G →* Matrix.unitaryGroup (V i) ℂ) :
    G →* Matrix.unitaryGroup (∀ i, V i) ℂ where
  toFun g := ⟨tensor (fun i => (ρ i g).val), by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (tensor (fun i => (ρ i g).val))ᴴ * _ = _
    rw [← tensor_adjoint, ← tensor_mul]
    refine Eq.trans ?_ tensor_one
    exact congrArg tensor (funext fun i => (ρ i g).property.1)⟩
  map_one' := by
    apply Subtype.ext
    simp only [map_one]
    exact tensor_one
  map_mul' g h := by
    apply Subtype.ext
    simp only [map_mul]
    exact tensor_mul (fun i => (ρ i g).val) (fun i => (ρ i h).val)

end Inequality.Ramification.Symmetric
end
