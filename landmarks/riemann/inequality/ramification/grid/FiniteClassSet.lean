import ClearAdeles
import LowerCount
import FromFrames

noncomputable section
namespace Inequality.Ramification.Grid
open New NumberField Quadratic.Level Quadratic.Level.Finite Quadratic.Level.Adjoint
open Definite Denominators Matrix Minimum Images
open Module
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

/-- The radius constant depends only on the number field. The
    denominator used to sample the grid may depend on the translate. -/
theorem full_growth : ∃ c, Spanning.FullGrowth D c := by
  obtain ⟨c, bound⟩ := height (E D)
  refine ⟨2 * c, ?_⟩
  intro n _ X
  obtain ⟨r, hr, clears⟩ := clear_family (E D)
    (fun p : Fin (width D) × Fin (width D) => (X⁻¹).val p.1 p.2)
  have h : Clears (r : O D) (X⁻¹).val := fun i j => clears (i, j)
  exact lower D hr h (bound (r * n))

variable (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

include hl in
theorem short_bases : ∃ B, Frames.ShortBases D B := by
  obtain ⟨_, growth⟩ := full_growth D
  exact Spanning.of_growth D hl growth

include hl in
theorem uniform : Bounded D :=
  Frames.bounded D (short_bases D hl).choose_spec

theorem finite : Finite (standardLevel D hl).Points :=
  finite_points D hl (uniform D hl)

theorem class_number :
    ∃ r : ℕ, 0 < r ∧ Uniform D r ∧
      Nat.card (standardLevel D hl).Points ≤ capacity D (r : O D) := by
  obtain ⟨r, hr, h⟩ := uniform D hl
  exact ⟨r, hr, h, Denominators.count D hl hr h⟩

end Inequality.Ramification.Grid
end
