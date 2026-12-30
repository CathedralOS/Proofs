import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Inequality
open Finset Real

-- At each place retain the cost of a witness matrix. The p-adic matrix and
-- its action are abstract. Only the empty matrix and block sum are used.
structure Places (V : Type) where
  Place : Type
  prime : Place → ℕ
  isPrime : ∀ p, (prime p).Prime
  carries : ∀ {I : Type}, Place → (I → V) → ℝ → Prop
  empty : ∀ {I : Type} [IsEmpty I] (p : Place) (y : I → V), carries p y 0
  block : ∀ {I : Type} [Fintype I] (p : Place) (y : I → V) (s : I → Prop) (a b : ℝ),
    carries p (fun i : {i // s i} => y i) a →
    carries p (fun i : {i // ¬ s i} => y i) b → carries p y (a + b)

namespace Places

variable {V : Type} (L : Places V) {I : Type}

def Index (y : I → V) (δ : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, (∀ l, 0 ≤ e l) ∧
    (∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, e l * log l ≤ δ) ∧
    ∀ p, L.carries p y (e (L.prime p))

variable {L}

theorem Index.add [Fintype I] {y : I → V} {s : I → Prop} {a b : ℝ}
    (left : L.Index (fun i : {i // s i} => y i) a)
    (right : L.Index (fun i : {i // ¬ s i} => y i) b) : L.Index y (a + b) := by
  obtain ⟨e, he, ha, hp⟩ := left
  obtain ⟨f, hf, hb, hq⟩ := right
  refine ⟨fun i => e i + f i, fun i => add_nonneg (he i) (hf i), ?_,
    fun p => L.block p y s _ _ (hp p) (hq p)⟩
  intro U primes
  simp only [add_mul, sum_add_distrib]
  exact add_le_add (ha U primes) (hb U primes)

-- Separate the family by translate, retaining all prime-indexed budgets.
theorem union [Fintype I] {G : Type} {image : G → Set V} {δ : ℝ} (t : Finset G)
    (single : ∀ g, ∀ {J : Type} [Fintype J] (z : J → V),
      (∀ j, z j ∈ image g) → L.Index z δ)
    (y : I → V) (covers : ∀ i, ∃ g ∈ t, y i ∈ image g) :
    L.Index y (t.card * δ) := by
  classical
  induction t using Finset.cons_induction generalizing I with
  | empty =>
    have : IsEmpty I := ⟨fun i => by simpa using covers i⟩
    exact ⟨0, fun _ => le_rfl, by simp, fun p => L.empty p y⟩
  | cons g t hg ih =>
    rw [card_cons, Nat.cast_succ, add_one_mul, add_comm]
    let s := fun i => y i ∈ image g
    apply Index.add (s := s)
    · exact single g _ fun i => i.property
    · apply ih
      intro i
      simpa [s, i.property] using covers i

end Places
end Inequality
