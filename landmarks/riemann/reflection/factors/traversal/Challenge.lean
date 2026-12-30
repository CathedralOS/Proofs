import Mathlib.NumberTheory.LSeries.Nonvanishing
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

private def restoreProduct (scope : Name) (terms : String) : CoreM Unit := do
  let names := [`separate, `cancel, `impossible, `factor, `at_index, `product_nonzero].map (scope ++ ·)
  Receive.declareModule ((names.zipIdx 4).map Prod.swap) terms
  for name in names do
    unless (← collectAxioms name).isEmpty do throwError "unexpected axiom in {name}"

run_meta do
  restoreProduct `Transported (include_str "product/terms.json")
  checkBodies `Native (include_str "native/terms.json")
  checkBodies `Roundtrip (include_str "from-lean/terms.json")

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

-- Keep altered proofs out of the environment until the caller is checked.
run_meta do
  restoreProduct `Inlined (include_str "inline/terms.json")
  refuse `SkipHead (include_str "skip-head/terms.json") ``Reference.extend
  refuse `SkipTail (include_str "skip-tail/terms.json") ``Reference.checkedProduct
  refuse `DropTail (include_str "from-lean-skip/terms.json") ``Reference.checkedProduct

-- Fix both concrete claims independently of the inserted caller.
private theorem requiredFinite {K : Type u} {I : Type w} [NormedField K]
    (s : Finset I) (a b : I → K)
    (bound : ∀ i ∈ s, ‖a i‖ ≤ 1) (growth : ∀ i ∈ s, 1 < ‖b i‖) :
    ∏ i ∈ s, (1 - a i * (b i)⁻¹) ≠ 0 :=
  Reflection.finiteProduct s a b bound growth

private theorem requiredFactors {M N : ℕ} (ψ : DirichletCharacter ℂ M) {s : ℂ}
    (hs : 0 < s.re) : ∏ p ∈ N.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s)) ≠ 0 :=
  Reflection.factors ψ hs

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
  for old in [``Finset.prod_induction, ``Finset.induction_on', ``Finset.induction_on,
      ``Reference.checkedProduct, ``Reference.extend, ``Reference.closedStep] do
    if used.contains old then throwError "unexpected induction shortcut"
  unless used.contains child do throwError "missing edge from {parent} to {child}"

private def requireType (actual required : Name) : CoreM Unit := do
  let proof ← getConstInfo actual
  let target ← getConstInfo required
  unless proof.levelParams.length == target.levelParams.length &&
      proof.type.instantiateLevelParams proof.levelParams (target.levelParams.map Level.param) == target.type do
    throwError "changed statement of {actual}"

private def refuseEdge (parent child : Name) (reason : String) : CoreM Unit := do
  let bypass ← try
    requireEdge parent child
    pure true
  catch e =>
    unless (← e.toMessageData.toString) == reason do throw e
    pure false
  if bypass then throwError "accepted a shortcut in {parent}"
  IO.println s!"Refused a shortcut in {parent} ({reason})."

run_meta do
  for name in [`Euler.productNonzero, `Euler.impossible, `Euler.separate] do
    if (← getEnv).contains name then throwError "unexpected handwritten proof {name}"
  requireType ``Reflection.productInduction ``shortcut
  requireType ``Reflection.finiteProduct ``requiredFinite
  requireType ``Reflection.factors ``requiredFactors
  refuseEdge ``shortcut ``Roundtrip.product "unexpected induction shortcut"
  refuseEdge ``Inlined.at_index ``Inlined.factor "missing edge from Inlined.at_index to Inlined.factor"
  for (parent, child) in [(``Native.product, ``Native.extend), (``Native.product, ``List.rec),
      (``Roundtrip.product, ``Roundtrip.extend), (``Roundtrip.product, ``List.rec),
      (``Reflection.productInduction, ``Roundtrip.product),
      (``Reflection.finiteProduct, ``Reflection.productInduction),
      (``Transported.impossible, ``Transported.separate),
      (``Transported.impossible, ``Transported.cancel),
      (``Transported.at_index, ``Transported.factor),
      (``Transported.product_nonzero, ``Transported.factor),
      (``Transported.product_nonzero, ``Transported.at_index),
      (``Transported.product_nonzero, ``Transported.impossible),
      (``Reflection.finiteProduct, ``Transported.product_nonzero),
      (``Reflection.factors, ``Reflection.finiteProduct)] do
    requireEdge parent child
  for name in [``Reflection.productInduction, ``Reflection.finiteProduct, ``Reflection.factors] do
    let axioms ← collectAxioms name
    unless axioms == #[`propext, `Classical.choice, `Quot.sound] do
      throwError "unexpected axioms in {name}: {axioms}"
    IO.println s!"verified {name}"
