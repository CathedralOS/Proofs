import Compare
import Receive

namespace Poincare.Descent.Reference
universe u

variable (V : Type u) (keepA keepB : V → V → Prop)
    (side : V → Prop) (reach : V → V → Prop) (c d : V)
    (chain : ∀ x, reach d x → reach x c → reach d c)
    (bridge : ∀ P : Prop, reach d c → P)
    (classify : ∀ x y, keepB x y → ∀ P : Prop, (keepA x y → P) → (reach x c → P) → P)
    (append : ∀ x y, side x → keepA x y → side y)
    (start : side c) (cross : keepA c d)
    (walk : ∀ v, reach d v → ∀ P : V → Prop, P d →
      (∀ x y, keepB x y → reach d x → P x → P y) → P v)

include chain bridge in
theorem no_return (x : V) (pre : reach d x) (P : Prop) (back : reach x c) : P :=
  bridge P (chain x pre back)

include chain bridge classify append in
theorem convert_step (x y : V) (step : keepB x y) (pre : reach d x) (prior : side x) : side y :=
  classify x y step (side y) (append x y prior)
    (no_return V reach c d chain bridge x pre (side y))

include chain bridge classify append start cross walk in
theorem convert_walk (v : V) (path : reach d v) : side v :=
  walk v path side (append c d start cross)
    (convert_step V keepA keepB side reach c d chain bridge classify append)

include bridge start in
theorem not_reverse (bottom : Prop) (rev : ∀ v, side v → reach d v) : bottom :=
  bridge bottom (rev c start)

include chain bridge classify append start cross walk in
theorem strict_descent (bottom Q : Prop)
    (strict : (∀ v, reach d v → side v) → ((∀ v, side v → reach d v) → bottom) → Q) : Q :=
  strict
    (convert_walk V keepA keepB side reach c d chain bridge classify append start cross walk)
    (not_reverse V side reach c d bridge start bottom)

end Poincare.Descent.Reference

open Lean Poincare.Descent.Reference in
run_meta do
  let input := include_str "descent.json"
  liftM <| Receive.declareModule [
    (4, `Transported.no_return), (5, `Transported.convert_step), (6, `Transported.convert_walk),
    (7, `Transported.not_reverse), (8, `Transported.strict_descent)] input
  Compare.check [
    (`Transported.no_return, ``no_return), (`Transported.convert_step, ``convert_step),
    (`Transported.convert_walk, ``convert_walk), (`Transported.not_reverse, ``not_reverse),
    (`Transported.strict_descent, ``strict_descent)]
