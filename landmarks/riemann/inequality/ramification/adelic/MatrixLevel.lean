import FiniteLattice
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel

noncomputable section
namespace Inequality.Ramification.Congruence
open Quadratic.Level.Finite NumberField Matrix

variable {K : Type} [Field K] [NumberField K] (s : 𝓞 K)
    {d : Type} [Fintype d] [DecidableEq d]

theorem closed {a b : Adeles K} (ha : a ∈ scaled K s.val) (hb : b ∈ scaled K s.val) :
    a * b ∈ scaled K s.val := by
  change ∃ x ∈ integers K, diagonal K s.val * x = a at ha
  change ∃ x ∈ integers K, diagonal K s.val * x = b at hb
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  have hs := (diagonal_iff K s.val).mpr ⟨s, rfl⟩
  exact ⟨_, (integers K).mul_mem hx ((integers K).mul_mem hs hy), (mul_assoc _ _ _).symm⟩

def Holds (B : Matrix d d (Adeles K)) : Prop :=
  ∀ i j, (B - 1) i j ∈ scaled K s.val

theorem mul {B C : Matrix d d (Adeles K)} (h : Holds s B) (k : Holds s C) :
    Holds s (B * C) := by
  have eq : B * C - 1 = (B - 1) * (C - 1) + (B - 1) + (C - 1) := by
    rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  intro i j
  rw [eq, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply]
  exact (scaled K s.val).add_mem ((scaled K s.val).add_mem
    ((scaled K s.val).sum_mem fun l _ => closed s (h i l) (k l j)) (h i j)) (k i j)

/-- Use integral congruences for both directions so the definition
    works in arbitrary subgroups of the finite general linear group. -/
def subgroup (H : Type) [Group H] (M : H →* Matrix d d (Adeles K)) : Subgroup H where
  carrier := {g | Holds s (M g) ∧ Holds s (M g⁻¹)}
  one_mem' := by simp [Holds]
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    change Holds s (M (a * b)) ∧ Holds s (M (a * b)⁻¹)
    rw [_root_.mul_inv_rev, map_mul, map_mul]
    exact ⟨mul s ha hb, mul s hb' ha'⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨ha', by rwa [inv_inv]⟩

theorem scalar_iff [Nonempty d] (x : Adeles K) :
    Holds s (Matrix.scalar d x) ↔ x - 1 ∈ scaled K s.val := by
  constructor
  · intro h
    obtain ⟨i⟩ := ‹Nonempty d›
    simpa using h i i
  · intro h i j
    by_cases e : i = j
    · subst j
      simpa using h
    · simp [Matrix.scalar, e]

end Inequality.Ramification.Congruence
end
