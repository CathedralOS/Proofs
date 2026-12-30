import Marginals

noncomputable section
namespace Inequality.Ramification.Contrast
open Module Finset
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {U : I → Type} [∀ i, CommGroup (U i)]
    [∀ i, Fintype (U i)]
variable {B : Type}

abbrev All (U : I → Type) (B : Type) := (∀ i, U i) × B
abbrev Selected (U : I → Type) [∀ i, One (U i)] (B : Type) := Interior U × B

def column (p : Selected U B) (q : All U B) : ℂ :=
  if q.2 = p.2 then kernel p.1 q.1 else 0

def keep (p : Selected U B) : All U B := (fun i => (p.1 i).val, p.2)

omit [DecidableEq I] [∀ i, Fintype (U i)] in
theorem delta (p q : Selected U B) : column p (keep q) = if q = p then 1 else 0 := by
  simp only [column, keep, sample, Prod.ext_iff]
  split <;> simp_all

theorem line (p : Selected U B) (b : B) :
    Balanced (fun x => column p (x, b)) := by
  intro x i
  by_cases h : b = p.2
  · simp only [column, h, ite_true, eq_self, axis]
  · simp [column, h]

theorem norm_sq [Fintype B] (p : Selected U B) :
    ∑ q : All U B, ‖column p q‖ ^ 2 = 2 ^ Fintype.card I := by
  rw [Fintype.sum_prod_type]
  simpa [column, apply_ite norm, ite_pow] using cost p.1

omit [DecidableEq I] [∀ i, Fintype (U i)] in
theorem integral (p : Selected U B) (q : All U B) :
    ∃ z : ℤ, (z : ℂ) = column p q := by
  refine ⟨if q.2 = p.2 then ∏ i,
    ((if q.1 i = (p.1 i).val then (1 : ℤ) else 0) - (if q.1 i = 1 then 1 else 0)) else 0, ?_⟩
  simp [column, kernel, sign, apply_ite ((↑) : ℤ → ℂ)]

omit [DecidableEq I] [∀ i, Fintype (U i)] in
theorem fixed (σ : ℂ ≃+* ℂ) (p : Selected U B) (q : All U B) :
    σ (column p q) = column p q := by
  obtain ⟨z, hz⟩ := integral p q
  rw [← hz, map_intCast]

end Inequality.Ramification.Contrast
end
