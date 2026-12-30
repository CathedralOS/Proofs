import Mathlib.Tactic.FinCases
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! A finite commutative ring where the row and column images differ. -/
namespace Quadratic.Level.Adjoint.Control
open Matrix TrivSqZeroExt

abbrev F := ZMod 2
abbrev R := TrivSqZeroExt F (F × F)
local instance : Finite R := inferInstanceAs (Finite (F × F × F))

/-- Products of the two ideal generators vanish. Each generator multiplies
a ring element using only its scalar coordinate. -/
theorem scale (u : F × F) (z : R) : inr u * z = inr (z.fst • u) := by
  calc
    _ = inr u * (inl z.fst + inr z.snd : R) := by rw [inl_fst_add_inr_snd_eq]
    _ = _ := by rw [mul_add, inr_mul_inr, add_zero, mul_comm, inl_mul_inr]

def A : Matrix (Fin 2) (Fin 2) R := !![inr (1, 0), inr (0, 1); 0, 0]

theorem row (x : Fin 2 → R) :
    A *ᵥ x = ![inr ((x 0).fst, (x 1).fst), 0] := by
  funext i
  fin_cases i <;>
    simp [A, mulVec, dotProduct, Fin.sum_univ_two, scale, ← inr_add, Prod.smul_mk]

theorem column (x : Fin 2 → R) :
    Aᵀ *ᵥ x = ![inr ((x 0).fst, 0), inr (0, (x 0).fst)] := by
  funext i
  fin_cases i <;>
    simp [A, mulVec, dotProduct, Fin.sum_univ_two, scale, Prod.smul_mk]

theorem unequal : Nat.card (Set.range Aᵀ.mulVec) < Nat.card (Set.range A.mulVec) := by
  let left : F → Set.range Aᵀ.mulVec := fun a =>
    ⟨Aᵀ *ᵥ ![inl a, 0], _, rfl⟩
  let right : F × F → Set.range A.mulVec := fun p =>
    ⟨A *ᵥ ![inl p.1, inl p.2], _, rfl⟩
  have small : Function.Surjective left := by
    rintro ⟨_, x, rfl⟩
    exact ⟨(x 0).fst, Subtype.ext ((column _).trans (column x).symm)⟩
  have large : Function.Injective right := by
    intro p q h
    have e : A *ᵥ ![inl p.1, inl p.2] = A *ᵥ ![inl q.1, inl q.2] := congrArg Subtype.val h
    rw [row, row] at e
    exact congrArg (fun z => (z 0).snd) e
  refine (Nat.card_le_card_of_surjective left small).trans_lt
    (lt_of_lt_of_le ?_ (Nat.card_le_card_of_injective right large))
  simp [F, Nat.card_eq_fintype_card, ZMod.card]

end Quadratic.Level.Adjoint.Control
