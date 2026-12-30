import Mathlib.NumberTheory.LSeries.Nonvanishing
import FiniteProduct
import Reference
import Compare
import Receive

open Lean Meta

private def checkBodies (scope : Name) (terms : String) : MetaM Unit := do
  let extend := scope ++ `extend
  let product := scope ++ `product
  let entries := [(4, extend), (9, product)]
  -- The ordinary receiver must continue refusing inductive constants.
  let .error "unexpected list family" := Receive.decodeModule entries terms |
    throwError "ordinary decoder accepted a traversal"
  liftM <| Receive.declareListModule entries terms
  Compare.check [(extend, ``Reference.extend), (product, ``Reference.checkedProduct)]
    (Compare.expand [``Reference.closedStep]) (shared := [``List, ``List.rec])

private def refuse (scope : Name) (terms : String) (expected : Name) : MetaM Unit := do
  try
    checkBodies scope terms
  catch e =>
    unless (← e.toMessageData.toString) == s!"different compiled proof body for {expected}" do
      throw e
    IO.println s!"Refused a well-typed replacement for {expected}."
    return
  throwError "accepted a replacement for {expected}"

run_meta do
  checkBodies `Native (include_str "native/terms.json")
  checkBodies `Roundtrip (include_str "from-lean/terms.json")
  refuse `SkipHead (include_str "skip-head/terms.json") ``Reference.extend
  refuse `SkipTail (include_str "skip-tail/terms.json") ``Reference.checkedProduct
  refuse `DropTail (include_str "from-lean-skip/terms.json") ``Reference.checkedProduct

namespace Reflection
open Complex DirichletCharacter

/-- Omega computes a value and proof together. Lean identifies the projection
with the product over the same enumeration, then forgets its ordering. -/
theorem productInduction {K : Type u} {I : Type w} [CommMonoid K] (s : Finset I)
    (f : I → K) (P : K → Prop) (closed : ∀ x y, P x → P y → P (x * y))
    (unit : P 1) (each : ∀ i ∈ s, P (f i)) :
    P (∏ i ∈ s, f i) := by
  let factor : ↥s → K := fun i => f i
  let run := Roundtrip.product K {x : K // P x} (↥s) 1 (· * ·) P
    Subtype.mk Subtype.val Subtype.property factor closed unit (fun i => each i i.property)
  have erase (xs : List (↥s)) : (run xs).val = (xs.map factor).prod := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.map_cons, List.prod_cons]
      exact congrArg (fun t => factor i * t) ih
  have result := (run s.attach.toList).property
  rw [erase, Finset.prod_map_toList] at result
  exact (Finset.prod_attach s f) ▸ result

-- @caller

end Reflection

-- Independent type check and a well-typed shortcut control.
private theorem shortcut {K : Type u} {I : Type w} [CommMonoid K] (s : Finset I)
    (f : I → K) (P : K → Prop) (closed : ∀ x y, P x → P y → P (x * y))
    (unit : P 1) (each : ∀ i ∈ s, P (f i)) :
    P (∏ i ∈ s, f i) :=
  Finset.prod_induction f P closed unit each

private def requireEdge (parent child : Name) : CoreM Unit := do
  let some body := (← getConstInfo parent).value? (allowOpaque := true)
    | throwError "missing {parent}"
  let used := body.getUsedConstantsAsSet
  for old in [``Finset.prod_induction, ``Finset.induction_on', ``Finset.induction_on] do
    if used.contains old then throwError "unexpected induction shortcut"
  unless used.contains child do throwError "missing edge from {parent} to {child}"

run_meta do
  let proof ← getConstInfo ``Reflection.productInduction
  let target ← getConstInfo ``shortcut
  unless proof.levelParams.length == 2 &&
      proof.type.instantiateLevelParams proof.levelParams (target.levelParams.map Level.param) == target.type do
    throwError "changed finite product law"
  let bypass ← try
    requireEdge ``shortcut ``Roundtrip.product
    pure true
  catch e =>
    unless (← e.toMessageData.toString) == "unexpected induction shortcut" do throw e
    pure false
  if bypass then throwError "accepted Finset.prod_induction"
  for (parent, child) in [(``Native.product, ``Native.extend), (``Native.product, ``List.rec),
      (``Roundtrip.product, ``Roundtrip.extend), (``Roundtrip.product, ``List.rec),
      (``Reflection.productInduction, ``Roundtrip.product),
      (``Reflection.finiteProduct, ``Reflection.productInduction),
      (``Reflection.finiteProduct, ``Euler.productNonzero),
      (``Reflection.factors, ``Reflection.finiteProduct)] do
    requireEdge parent child
  for name in [``Reflection.productInduction, ``Reflection.finiteProduct, ``Reflection.factors] do
    let axioms ← collectAxioms name
    unless axioms == #[`propext, `Classical.choice, `Quot.sound] do
      throwError "unexpected axioms in {name}: {axioms}"
    IO.println s!"verified {name}"
