import SeparateVectors
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Span.TensorProduct

noncomputable section
namespace Inequality.Ramification.Spanning

open Module Submodule

variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem span_count [IsTorsionFree ℤ V] (S : Set V) (hs : S.Finite) {m : ℕ} (hm : m ≠ 0)
    (separate : ∀ v w : S, ∀ z ∈ span ℤ S, v.val - w.val = (m : ℤ) • z → v = w) :
    Nat.card S ≤ m ^ finrank ℚ (span ℚ S) := by
  let L := span ℤ S
  have : NeZero m := ⟨hm⟩
  have : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ hs
  let f : S → L := fun v => ⟨v.val, subset_span v.property⟩
  have inj : Function.Injective (fun v => ModN.mkQ m (f v)) := by
    intro v w eq
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).mp eq
    exact separate v w z.val z.property (congrArg Subtype.val hz.symm)
  refine (Nat.card_le_card_of_injective _ inj).trans_eq ?_
  rw [ModN.natCard_eq, finrank_span_eq_finrank_span ℤ ℚ]

theorem rank_drop (K : Type) [Field K] [NumberField K] [Module K V] [IsScalarTower ℚ K V]
    [FiniteDimensional K V] [FiniteDimensional ℚ V] {S : Set V} (h : span K S ≠ ⊤) :
    finrank ℚ (span ℚ S) ≤ finrank ℚ K * (finrank K V - 1) := by
  have small : span ℚ S ≤ (span K S).restrictScalars ℚ := span_le.mpr subset_span
  refine (Submodule.finrank_mono small).trans ?_
  change finrank ℚ (span K S) ≤ _
  rw [← Module.finrank_mul_finrank ℚ K]
  exact Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (Submodule.finrank_lt h))

end Inequality.Ramification.Spanning
end
