import Receive
import Compare
import Cancel
import FiniteProduct

/-! Structural comparison with the native six-definition Euler module.
The Lean-first proof spells out the equality chain. The native module
instead invokes the separately proved Cancellation.cancel at this step. -/

namespace Reference
open Euler

theorem impossible {X : Type u} (zero one : X) (sub mul : X → X → X) (inv : X → X)
    (rel : X → X → Prop) (nz small large : X → Prop) (F : Prop)
    (chain : ∀ x y z, rel x y → rel y z → rel x z)
    (right : ∀ x y z, rel x y → rel (mul x z) (mul y z))
    (left : ∀ x y z, rel x y → rel (mul z x) (mul z y))
    (assoc : ∀ x y z, rel (mul (mul x y) z) (mul x (mul y z)))
    (leftUnit : ∀ x, rel x (mul one x)) (rightUnit : ∀ x, rel (mul x one) x)
    (inverse : ∀ x, nz x → rel (mul (inv x) x) one)
    (difference : ∀ x y, rel (sub x y) zero → rel x y)
    (introduce : ∀ x, (rel x zero → F) → nz x)
    (move : ∀ x y, rel x y → small y → small x)
    (disjoint : ∀ x, small x → large x → F) (bottom : small zero)
    (a b : X) (bounded : small a) (grows : large b)
    (vanish : rel (sub one (mul a (inv b))) zero) : F := by
  have nonzero := introduce b (separate rel small large F move disjoint b zero grows bottom)
  have unit := difference _ _ vanish
  have equal := Cancellation.cancel one mul inv rel nz chain right left assoc
    leftUnit rightUnit inverse a b nonzero unit
  exact separate rel small large F move disjoint b a grows bounded equal

end Reference

open Lean

-- Reuse the identical finite-product induction with the cancellation-based
-- proof at its single call site. The kernel checks the original type again.
run_meta do
  let .thmInfo original ← getConstInfo ``Euler.productNonzero | throwError "expected a theorem"
  let value := original.value.replace fun
    | .const ``Euler.impossible us => some (mkConst ``Reference.impossible us)
    | _ => none
  unless value != original.value do throwError "missing Euler.impossible"
  addDecl (.thmDecl { original with name := `Reference.product, value })

private def entries := [(4, `Native.separate), (5, `Native.cancel), (6, `Native.impossible),
  (7, `Native.factor), (8, `Native.atIndex), (9, `Native.product)]

private def references := [``Euler.separate, ``Cancellation.cancel, ``Reference.impossible,
  ``Euler.factor, ``Euler.atIndex, ``Reference.product]

run_meta do
  liftM <| Receive.declareModule entries (include_str "terms.json")
  let names := entries.map Prod.snd
  unless names.length == references.length do throwError "missing references"
  for name in names ++ references do
    unless (← collectAxioms name).isEmpty do throwError "axiom in {name}"
  Compare.authored (names.zip references)
  -- Optional cross-check against the earlier recorded Lean rendering.
  if (← getEnv).header.moduleNames.contains `Saved then
    Compare.check (entries.map fun (i, n) => (n, Name.str `Saved s!"d{i}"))

-- A change preserving the type and even the normal form must be caught
-- by the structural check. Wrap just the final proof in a beta redex.
run_meta do
  let proof := include_str "terms.json"
  let .arr rows ← IO.ofExcept (Json.parse proof) | throwError "expected rows"
  let row := rows.back!
  let ty ← IO.ofExcept (row.getObjVal? "type")
  let body ← IO.ofExcept (row.getObjVal? "body")
  let idFn := Json.arr #[.str "lambda", ty, .arr #[.str "var", .num 0]]
  let wrapped := row.setObjVal! "body" (.arr #[.str "apply", idFn, body])
  let altered := Json.compress (.arr (rows.pop.push wrapped))
  let other := entries.map fun (i, n) => (i, `Extra ++ n)
  liftM <| Receive.declareModule other altered
  let accepted ← try
    Compare.authored ((other.map Prod.snd).zip references)
    pure true
  catch e =>
    unless (← e.toMessageData.toString).contains "different handwritten proof body for Reference.product" do
      throw e
    pure false
  if accepted then throwError "accepted extra application in product proof"
  IO.println "Refused the well-typed replacement body."
