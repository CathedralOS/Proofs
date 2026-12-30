import Mathlib.NumberTheory.LSeries.Nonvanishing
import Compare
import Receive
import FiniteProduct
import ProductInduction

open Lean

-- The caller needs the named reflection proof and the entire product
-- module. Only the first two product declarations belong to the independently
-- targeted single-factor certificate.
run_meta do
  let pairs := [(`Transported.separate, ``Euler.separate), (`Transported.impossible, ``Euler.impossible),
    (`Transported.factor, ``Euler.factor), (`Transported.at_index, ``Euler.atIndex),
    (`Transported.product_nonzero, ``Euler.productNonzero)]
  let entries := (pairs.map Prod.fst).zipIdx 4 |>.map Prod.swap
  let terms := include_str "product/terms.json"
  liftM <| Receive.declareModule entries terms
  liftM <| Receive.declareModule [(4, `Transported.reflect_zero)] (include_str "reflection/terms.json")
  let laws := [(`Transported.insert_step, ``Euler.insertStep), (`Transported.product_induction, ``Euler.productInduction)]
  liftM <| Receive.declareModule ((laws.map Prod.fst).zipIdx 4 |>.map Prod.swap)
    (include_str "induction/native/terms.json")
  Compare.authored pairs
  Compare.authored laws
  for name in `Transported.reflect_zero :: (pairs ++ laws).flatMap (fun (a,b) => [a,b]) do
    unless (← collectAxioms name).isEmpty do throwError "axiom in {name}"

-- The driver supplies both copies of Factors.lean from the pinned workspace.
namespace Authored
-- @authored
end Authored

namespace Reflection
open Complex DirichletCharacter
-- @restored
-- @strip

-- @counterexamples

-- This deliberately short-circuits the proof with the old Mathlib rule.
-- It has exactly the desired type and must fail the dependency check.
private theorem shortcut {K : Type u} {I : Type w} [CommMonoid K] (s : Finset I)
    (f : I → K) (P : K → Prop) (closed : ∀ x y, P x → P y → P (x * y))
    (unit : P 1) (each : ∀ i ∈ s, P (f i)) :
    P (∏ i ∈ s, f i) :=
  Finset.prod_induction f P closed unit each

private def requireInduction (name proof : Name) : CoreM Unit := do
  let target ← getConstInfo ``shortcut
  let law ← getConstInfo name
  unless law.levelParams.length == 2 &&
      law.type.instantiateLevelParams law.levelParams (target.levelParams.map Level.param) == target.type do
    throwError "changed induction rule {name}"
  let some body := law.value? (allowOpaque := true) | throwError "missing proof {name}"
  let used := body.getUsedConstantsAsSet
  if used.contains ``Finset.prod_induction then throwError "bypassed structural induction"
  for dependency in [proof, ``Finset.induction_on', ``Finset.prod_empty, ``Finset.prod_insert] do
    unless used.contains dependency do throwError "missing {dependency} in {name}"

run_meta do
  requireInduction ``Authored.productInduction ``Euler.productInduction
  requireInduction ``Reflection.productInduction ``Transported.product_induction
  let accepted ← try
    requireInduction ``shortcut ``Transported.product_induction
    pure true
  catch e =>
    unless (← e.toMessageData.toString).contains "bypassed structural induction" do throw e
    pure false
  if accepted then throwError "accepted the original product rule"
  IO.println "Rejected Finset.prod_induction in place of the derived law."

-- Keep the two universes, finite set, strict bound and inverse explicit.
-- Comparing compiled types also rejects a stronger or weaker premise.
theorem required {K : Type u} {I : Type w} [NormedField K] (s : Finset I) (a b : I → K)
    (bounded : ∀ i ∈ s, ‖a i‖ ≤ 1) (grows : ∀ i ∈ s, 1 < ‖b i‖) :
    ∏ i ∈ s, (1 - a i * (b i)⁻¹) ≠ 0 :=
  Reflection.finiteProduct s a b bounded grows

run_meta do
  let target ← getConstInfo ``required
  for name in [``Authored.finiteProduct, ``Reflection.finiteProduct] do
    let proof ← getConstInfo name
    unless proof.levelParams.length == 2 &&
        proof.type.instantiateLevelParams proof.levelParams (target.levelParams.map Level.param) == target.type do
      throwError "changed finite product theorem {name}"
  for (parent, child) in [
      (``Authored.finiteProduct, ``Euler.productNonzero),
      (``Authored.finiteProduct, ``Authored.productInduction),
      (``Reflection.strip, ``Reflection.factors), (``Reflection.strip, ``Transported.reflect_zero),
      (``Reflection.factors, ``Reflection.finiteProduct),
      (``Reflection.finiteProduct, ``Reflection.productInduction),
      (``Transported.product_induction, ``Transported.insert_step),
      (``Reflection.finiteProduct, ``Transported.product_nonzero),
      (``Transported.product_nonzero, ``Transported.impossible),
      (``Transported.product_nonzero, ``Transported.at_index),
      (``Transported.product_nonzero, ``Transported.factor),
      (``Transported.at_index, ``Transported.factor),
      (``Transported.impossible, ``Transported.separate)] do
    let some body := (← getConstInfo parent).value? (allowOpaque := true)
      | throwError "missing {parent}"
    if body.getUsedConstantsAsSet.contains ``Finset.prod_induction then
      throwError "unexpected product rule in {parent}"
    unless body.getUsedConstantsAsSet.contains child do
      throwError "missing proof dependency from {parent} to {child}"
  for name in [``Authored.finiteProduct, ``Reflection.finiteProduct, ``Reflection.factors,
               ``Reflection.strip, ``FactorControls.boundary, ``FactorControls.needInverse] do
    let axioms ← collectAxioms name
    unless axioms == #[`propext, `Classical.choice, `Quot.sound] do
      throwError "unexpected axioms in {name}: {axioms}"
    IO.println s!"verified {name}"
