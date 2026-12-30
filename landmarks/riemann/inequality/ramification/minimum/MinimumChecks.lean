import SeparateVectors
import Lean.Util.CollectAxioms

noncomputable section
namespace Inequality.Ramification.Minimum
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Frames Matrix
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

/-- The lower bound is sharp at the identity, in every positive dimension. -/
theorem sharp (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D) :
    ∃ v : Vector D, Inside D 1 v ∧ v ≠ 0 ∧ ∀ σ, energy D σ v = 1 := by
  let i : Fin (width D) := ⟨0, width_pos D hl⟩
  let v : Vector D := Pi.single i 1
  refine ⟨v, ?_, ?_, ?_⟩
  · intro j
    rw [inv_one]
    change ((1 : Matrix _ _ (A D)) *ᵥ (embed D ∘ v)) j ∈ integers (E D)
    rw [one_mulVec, Function.comp_apply]
    by_cases h : j = i
    · simp [v, h]
    · simp [v, Pi.single_eq_of_ne h]
  · intro h
    have impossible := congrFun h i
    simp [v] at impossible
  · intro σ
    unfold energy
    rw [Finset.sum_eq_single i]
    · simp [v]
    · intro j _ ne
      simp [v, Pi.single_eq_of_ne ne]
    · simp

open Lean in
run_cmd do
  for name in [``integral_norm, ``norm_eq, ``lower, ``divide, ``separates, ``count, ``uniform_count,
      ``sharp, ``extract, ``short] do
    let axioms ← collectAxioms name
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axioms}"
  logInfo "Checked lattice minimum, sharpness, uniform count and basis extraction"

end Inequality.Ramification.Minimum
end
