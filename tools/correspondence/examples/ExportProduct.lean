import Lift
import FiniteProduct
import ProductInduction

open Lean

private def bindings : List Lift.Binding := [
  ⟨``Euler.separate, "separate", true⟩, ⟨``Euler.impossible, "impossible", true⟩,
  ⟨``Euler.factor, "factor", false⟩, ⟨``Euler.atIndex, "at_index", true⟩,
  ⟨``Euler.productNonzero, "product_nonzero", true⟩]

private opaque hiddenFactor (X : Type u) (I : Type w) (one : X)
    (sub mul : X → X → X) (inv : X → X) (a b : I → X) (i : I) : X :=
  Euler.factor X I one sub mul inv a b i

run_meta do
  let headers := include_str "headers.txt"
  let refuse (inputs : List Lift.Binding) (text reason : String) := do
    let accepted ← try
      discard <| Lift.moduleSource inputs text
      pure true
    catch e =>
      unless (← e.toMessageData.toString).contains reason do throw e
      pure false
    if accepted then throwError "expected refusal for {reason}"
  refuse [⟨``hiddenFactor, "factor", false⟩] headers "expected definition"
  refuse (bindings.eraseIdx 1) headers "unknown helper Euler.impossible"
  refuse bindings (headers.replace "X: |proof|::Type<u>" "X: |proof|::Type<w>") "invalid carrier level"
  let result ← Lift.moduleSource bindings headers
  unless result.contains "factor::<X, I>(" && result.contains "at_index::<u, w, v, X, I>(" do
    throwError "expected inferred levels for the factor and explicit levels for its proof"
  IO.println s!"omega-source {(Json.str result).compress}"

run_meta do
  let laws : List Lift.Binding := [
    ⟨``Euler.insertStep, "insert_step", true⟩,
    ⟨``Euler.productInduction, "product_induction", true⟩]
  let source ← Lift.moduleSource laws (include_str "insert.txt")
  IO.println s!"insert-source {(Json.str source).compress}"
