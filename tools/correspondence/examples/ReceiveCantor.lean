import Cantor
import Receive
import Compare

/-! Handwritten witnesses for the exact application trees of both certificates.
These are compiled only after extracting the Omega proof from Cantor.missing. -/


namespace Reference

theorem refute (P F : Prop) (forward : P → P → F) (p : P) : F := forward p p

theorem diagonal (A : Type u) (rows : A → A → Prop) (F : Prop) (a : A)
    (forward : rows a a → rows a a → F)
    (backward : (rows a a → F) → rows a a) : F :=
  refute (rows a a) F forward (backward (refute (rows a a) F forward))

theorem native (A : Type u) (rows : A → A → Prop) (F : Prop) (a : A)
    (forward : ∀ x, rows a x → rows x x → F)
    (backward : ∀ x, (rows x x → F) → rows a x) : F :=
  diagonal A rows F a (forward a) (backward a)

theorem lifted (A : Type u) (rows : A → A → Prop) (F : Prop) (a : A)
    (forward : ∀ x, rows a x → rows x x → F) (p : rows a a) : F :=
  forward a p p

theorem translated (A : Type u) (rows : A → A → Prop) (F : Prop) (a : A)
    (forward : ∀ x, rows a x → rows x x → F)
    (backward : ∀ x, (rows x x → F) → rows a x) : F :=
  lifted A rows F a forward (backward a (lifted A rows F a forward))

end Reference

open Lean

run_meta do
  let install (terms : String) (pairs : List (Name × Name)) (other : Name) := do
    let entries := (pairs.map Prod.fst).zipIdx 4 |>.map Prod.swap
    liftM <| Receive.declareModule entries terms
    Compare.check pairs
    -- Both final declarations have the same type. Swapping them must still
    -- fail the structural comparison after all earlier helpers match.
    let accepted ← try
      Compare.check (pairs.dropLast ++ [(pairs.getLast!.1, other)])
      pure true
    catch e =>
      unless (← e.toMessageData.toString).contains s!"different compiled proof body for {other}" do
        throw e
      pure false
    if accepted then throwError "accepted a different diagonal proof"
  install (include_str "native/terms.json") [(`Native.refute, ``Reference.refute),
    (`Native.diagonal, ``Reference.diagonal), (`Native.missing, ``Reference.native)] ``Reference.translated
  install (include_str "from_lean/terms.json") [(`Lifted.refute, ``Reference.lifted),
    (`Lifted.missing, ``Reference.translated)] ``Reference.native

namespace Challenge
open OmegaProofs.Cantor
variable {A : Type u}

theorem native (rows : A → Set A) : ¬ Function.Surjective rows :=
  fromMissing rows (Native.missing A (fun i j => j ∈ rows i))

theorem translated (rows : A → Set A) : ¬ Function.Surjective rows :=
  fromMissing rows (Lifted.missing A (fun i j => j ∈ rows i))

run_meta do
  for (n, proof) in [(``native, ``Native.missing), (``translated, ``Lifted.missing)] do
    let .thmInfo info ← getConstInfo n | throwError "expected a theorem"
    let refs := info.value.getUsedConstantsAsSet
    unless refs.contains proof && refs.contains ``fromMissing &&
        !refs.contains ``OmegaProofs.Cantor.missing && !refs.contains ``Function.cantor_surjective do
      throwError "unexpected Cantor dependencies"
    unless (← collectAxioms n).isEmpty do throwError "unexpected axiom"
    IO.println s!"verified {n} via {proof} and fromMissing without axioms"

end Challenge
