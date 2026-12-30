import OrbitHeight

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

open Module Levels
open scoped Classical

variable {r : ℕ} (R : Representatives (standard D) hl (r : O D))

abbrev Slot := (standardLevel D hl).Points × BasisIndex D

def readRaw : SourceForms D hl ≃ₗ[ℂ] (Slot D hl → ℂ) where
  toFun f p := (normalized D).symm (sectionEval D hl R f p.1) p.2
  invFun v := (sectionEval D hl R).symm (fun c => normalized D (fun s => v (c, s)))
  left_inv f := by simp
  right_inv v := by ext; simp
  map_add' u v := by ext; simp
  map_smul' z v := by ext; simp

variable [Fintype (standardLevel D hl).Points]

def atom : Basis (Slot D hl) ℂ (SourceForms D hl) :=
  Basis.ofEquivFun (readRaw D hl R)

theorem atom_at (p : Slot D hl) (c : (standardLevel D hl).Points) :
    sectionEval D hl R (atom D hl R p) c =
      normalized D (fun s => (Pi.single p 1 : Slot D hl → ℂ) (c, s)) := by
  have values : readRaw D hl R (atom D hl R p) = Pi.single p 1 := by simp [atom]
  rw [← values]
  exact ((normalized D).apply_symm_apply _).symm

def generator (p : Slot D hl) := (r : ℂ) ^ totalDegree D • atom D hl R p

theorem generator_mem (p : Slot D hl) : IntegralForm D hl (generator D hl R p) := by
  apply from_representatives D hl R
  intro c
  change sectionEval D hl R (atom D hl R p) c ∈ _
  rw [atom_at]
  refine ⟨fun s => (Pi.single p 1 : Slot D hl → O D) (c, s), ?_⟩
  apply congrArg (normalized D)
  funext s
  by_cases h : (c, s) = p
  · simp [Function.comp, h]
  · simp [Function.comp, Pi.single_eq_of_ne h]

theorem generator_span (hr : 0 < r) :
    Submodule.span ℂ (Set.range (generator D hl R)) = ⊤ := by
  refine top_unique ?_
  rw [← (atom D hl R).span_eq, Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  refine (Submodule.smul_mem_iff _ (pow_ne_zero (totalDegree D)
    (Nat.cast_ne_zero.mpr hr.ne' : (r : ℂ) ≠ 0))).mp ?_
  exact Submodule.subset_span (Set.mem_range_self p)

end Inequality.Ramification.Symmetric
end
