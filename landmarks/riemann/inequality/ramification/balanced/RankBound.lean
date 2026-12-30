import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace Inequality.Ramification.Balanced
open Module

variable {S : Type} [AddCommGroup S] [Module ℂ S]

variable {O : Type} [CommRing O]
  (σ : O →+* ℂ) (M : AddSubgroup S)

def ClosedUnder : Prop := ∀ a : O, ∀ x ∈ M, σ a • x ∈ M

/-- An independent family in the subgroup gives independent copies of
    the coefficient ring, using only its chosen complex embedding. -/
theorem span_rank_bound [Module.Free ℤ O] [Module.Finite ℤ O] [FiniteDimensional ℂ S] [Module.Finite ℤ M]
    (inj : Function.Injective σ) (keep : ClosedUnder σ M) :
    finrank ℂ (Submodule.span ℂ (M : Set S)) * finrank ℤ O ≤ finrank ℤ M := by
  obtain ⟨v, mem, _, independent⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℂ (M : Set S)
  let I := Fin (finrank ℂ (Submodule.span ℂ (M : Set S)))
  let combine : (I → O) →+ M :=
    { toFun x := ⟨∑ i, σ (x i) • v i, M.sum_mem fun i _ => keep _ _ (mem i)⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' x y := by apply Subtype.ext; simp [add_smul, Finset.sum_add_distrib] }
  have inject : Function.Injective combine := by
    intro x y eq
    exact funext fun i => inj ((Fintype.linearIndependent_iffₛ.mp independent)
      (σ ∘ x) (σ ∘ y) (congrArg Subtype.val eq) i)
  have rank := LinearMap.finrank_le_finrank_of_injective (f := combine.toIntLinearMap) inject
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at rank
  exact rank

variable (W : Submodule ℂ S)

/-- The actual intersection, viewed in the original ambient space. -/
def part : AddSubgroup S := M ⊓ W.toAddSubgroup

def includePart : part M W →+ M where
  toFun v := ⟨v.val, v.property.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem part_finite [Module.Finite ℤ M] : Module.Finite ℤ (part M W) :=
  Module.Finite.of_injective (includePart M W).toIntLinearMap
    (fun _ _ h => Subtype.ext (congrArg (fun z : M => z.val) h))

theorem part_free [Module.Finite ℤ M] [Module.Free ℤ M] : Module.Free ℤ (part M W) := by
  have := part_finite M W
  have inject : Function.Injective (includePart M W).toIntLinearMap :=
    fun _ _ h => Subtype.ext (congrArg (fun z : M => z.val) h)
  have : Module.IsTorsionFree ℤ (part M W) := inject.moduleIsTorsionFree _ (map_smul _)
  infer_instance

theorem part_closed (keep : ClosedUnder σ M) : ClosedUnder σ (part M W) :=
  fun a x h => ⟨keep a x h.1, W.smul_mem _ h.2⟩

end Inequality.Ramification.Balanced
end
