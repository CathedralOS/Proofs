import Mathlib.NumberTheory.LSeries.Nonvanishing
import Compare
import Receive
import FiniteProduct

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
  Compare.authored pairs
  for name in `Transported.reflect_zero :: pairs.flatMap (fun (a,b) => [a,b]) do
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
      (``Authored.finiteProduct, ``Finset.prod_induction),
      (``Reflection.strip, ``Reflection.factors), (``Reflection.strip, ``Transported.reflect_zero),
      (``Reflection.factors, ``Reflection.finiteProduct),
      (``Reflection.finiteProduct, ``Finset.prod_induction),
      (``Reflection.finiteProduct, ``Transported.product_nonzero),
      (``Transported.product_nonzero, ``Transported.impossible),
      (``Transported.product_nonzero, ``Transported.at_index),
      (``Transported.product_nonzero, ``Transported.factor),
      (``Transported.at_index, ``Transported.factor),
      (``Transported.impossible, ``Transported.separate)] do
    let some body := (← getConstInfo parent).value? (allowOpaque := true)
      | throwError "missing {parent}"
    unless body.getUsedConstantsAsSet.contains child do
      throwError "missing proof dependency from {parent} to {child}"
  for name in [``Authored.finiteProduct, ``Reflection.finiteProduct, ``Reflection.factors,
               ``Reflection.strip, ``FactorControls.boundary, ``FactorControls.needInverse] do
    let axioms ← collectAxioms name
    unless axioms == #[`propext, `Classical.choice, `Quot.sound] do
      throwError "unexpected axioms in {name}: {axioms}"
    IO.println s!"verified {name}"
