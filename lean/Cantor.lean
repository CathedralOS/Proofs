import Mathlib.Logic.Function.Basic

namespace OmegaProofs.Cantor

universe u
variable {A : Type u}

-- The Prop interpretation of the Omega signature, with the conclusion F
-- still arbitrary. No use of equality of predicates or classical choice.
def Missing (rows : A → Set A) : Prop :=
  ∀ (F : Prop) (a : A),
    (∀ x, x ∈ rows a → x ∈ rows x → F) →
    (∀ x, (x ∈ rows x → F) → x ∈ rows a) → F

theorem missing (rows : A → Set A) : Missing rows := by
  intro F a forward backward
  have refute : a ∈ rows a → F := fun p => forward a p p
  exact refute (backward a refute)

-- Check the reduction separately so that it cannot silently use the
-- upstream theorem in place of its premise.
theorem fromMissing (rows : A → Set A) (h : Missing rows) :
    ¬ Function.Surjective rows := by
  intro onto
  obtain ⟨a, ha⟩ := onto {x | x ∉ rows x}
  apply h False a
  · intro x hx
    rw [ha] at hx
    exact hx
  · intro x hx
    rw [ha]
    exact hx

theorem cantor (rows : A → Set A) : ¬ Function.Surjective rows :=
  fromMissing rows (missing rows)

example (rows : A → Set A) : ¬ Function.Surjective rows :=
  Function.cantor_surjective rows

#print axioms cantor
end OmegaProofs.Cantor
