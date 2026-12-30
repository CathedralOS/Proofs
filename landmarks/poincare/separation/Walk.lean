import Compare
import Receive

-- The reference statements spell out the edge invariant and the induction
-- principle for a finite walk. The geometry below uses the recovered bodies.
namespace Poincare.Separation.Reference
universe u
variable (V : Type u) (edge same : V → V → Prop)
    (keep : ∀ a b, edge a b → same a b)
    (chain : ∀ a b c, same a b → same b c → same a c)

include keep chain in
theorem advance (x a b : V) (step : edge a b) (prior : same x a) : same x b :=
  chain x a b prior (keep a b step)

include keep chain in
theorem path_constant (x y : V) (start : same x x)
    (walk : ∀ P : V → Prop, P x → (∀ a b, edge a b → P a → P b) → P y) : same x y :=
  walk (same x) start (advance V edge same keep chain x)

end Poincare.Separation.Reference

open Lean Poincare.Separation.Reference in
run_meta do
  let input := include_str "bridge.json"
  liftM <| Receive.declareModule [(4, `Transported.advance), (5, `Transported.path_constant)] input
  Compare.check [(`Transported.advance, ``advance), (`Transported.path_constant, ``path_constant)]
