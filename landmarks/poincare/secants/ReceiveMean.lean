import Receive
import Compare
import Lean.Util.CollectAxioms

namespace Poincare.Secants.Reference
universe u

theorem return_from_secant (Time X : Type u) (add : Time → Time → Time)
    (flow : Time → X → X) (eq : X → X → Prop)
    (reverse : ∀ x y, eq x y → eq y x) (chain : ∀ x y z, eq x y → eq y z → eq x z)
    (action : ∀ s t x, eq (flow (add s t) x) (flow s (flow t x)))
    (cancel : ∀ s x y, eq (flow s x) (flow s y) → eq x y)
    (z : X) (s t : Time) (closed : eq (flow (add s t) z) (flow s z)) : eq (flow t z) z :=
  cancel s _ _ (chain _ _ _ (reverse _ _ (action s t z)) closed)

theorem average_nonzero (Time X : Type u) (add : Time → Time → Time)
    (flow : Time → X → X) (eq : X → X → Prop)
    (reverse : ∀ x y, eq x y → eq y x) (chain : ∀ x y z, eq x y → eq y z → eq x z)
    (action : ∀ s t x, eq (flow (add s t) x) (flow s (flow t x)))
    (cancel : ∀ s x y, eq (flow s x) (flow s y) → eq x y)
    (zero : X) (mul : Time → X → X) (sub : X → X → X) (absurd : Prop)
    (vanishes : ∀ t x, eq x zero → eq (mul t x) zero)
    (endpoints : ∀ x y, eq (sub x y) zero → eq x y)
    (z : X) (s t : Time) (mean : X)
    (displacement : eq (mul t mean) (sub (flow (add s t) z) (flow s z)))
    (free : eq (flow t z) z → absurd) (stopped : eq mean zero) : absurd :=
  free (return_from_secant Time X add flow eq reverse chain action cancel z s t
    (endpoints _ _ (chain _ _ _ (reverse _ _ displacement) (vanishes t mean stopped))))

end Poincare.Secants.Reference

open Lean Poincare.Secants.Reference in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.return_from_secant),
    (5, `Transported.average_nonzero)] (include_str "mean.json")
  Compare.check [(`Transported.return_from_secant, ``return_from_secant),
    (`Transported.average_nonzero, ``average_nonzero)]

open Lean in
run_cmd do
  unless (← collectAxioms ``Transported.average_nonzero).isEmpty do
    throwError "Unexpected axiom in average_nonzero"
