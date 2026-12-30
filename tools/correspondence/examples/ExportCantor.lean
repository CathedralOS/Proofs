import Lift
import Cantor

open Lean OmegaProofs.Cantor

-- Check the Set interpretation in the reverse direction before lifting.
example : ∀ (A : Type u) (rows : A → A → Prop) (F : Prop) (a : A),
    (∀ x, rows a x → rows x x → F) → (∀ x, (rows x x → F) → rows a x) → F :=
  fun A rows => @missing A (fun i => Set.ofPred (rows i))

private def sig : Lift.Interface := {
  name := "missing", carrier := "A", result := "F"
  params := #[⟨"rows", "A -> A -> |proof|::Strict<v>", true⟩, ⟨"F", "|proof|::Strict<v>", false⟩,
              ⟨"a", "A", false⟩, ⟨"forward", "(x: A) -> rows(a, x) -> rows(x, x) -> F", true⟩,
              ⟨"backward", "(x: A) -> (rows(x, x) -> F) -> rows(a, x)", true⟩] }

-- A different valid proof with the same interface must change the translation.
private theorem alternate {A : Type u} (rows : A → Set A) : Missing rows := by
  intro F a direction converse
  have refute : a ∈ rows a → F := fun p => direction a p p
  exact direction a (converse a refute) (converse a refute)

run_meta do
  let original ← Lift.theoremSource sig ``OmegaProofs.Cantor.missing
  let changed ← Lift.theoremSource sig ``alternate
  unless original != changed && changed.contains "forward(a, backward(a," do
    throwError "changed Lean application was lost"
  for bad in [r#"{"var":6}"#, r#"{"const":"Classical.choice"}"#,
              r#"{"domain":{"var":0},"result":{"var":2},"body":{"domain":{"var":0}}}"#] do
    if (Lift.source sig (← IO.ofExcept (Json.parse bad))).isOk then
      throwError "accepted an unsupported proof term"
  IO.println s!"omega-source {(Json.str original).compress}"
