import Receive
import Compare
import Lean.Util.CollectAxioms

namespace Inequality.Ramification.Reference

theorem balanced (R : Type u) (mul : R → R → R) (le : R → R → Prop) (nonneg : R → Prop)
    (chain : ∀ a b c, le a b → le b c → le a c)
    (swap : ∀ a b c d, le (mul (mul a b) (mul c d)) (mul (mul a c) (mul b d)))
    (product : ∀ a b c d, le a b → le c d → nonneg c → nonneg b → le (mul a c) (mul b d))
    (x y pivot left right price : R)
    (cancel : ∀ a b, le (mul a (mul price price)) (mul b (mul price price)) → le a b)
    (scale : ∀ a b, le a b → le (mul (mul pivot pivot) a) (mul (mul pivot pivot) b))
    (first : le (mul x price) (mul pivot left)) (second : le (mul y price) (mul pivot right))
    (safe : nonneg (mul y price)) (upper : nonneg (mul pivot left))
    (costs : le (mul left right) (mul price price)) :
    le (mul x y) (mul pivot pivot) :=
  cancel _ _ (chain _ _ _ (swap x y price price)
    (chain _ _ _ (product _ _ _ _ first second safe upper)
      (chain _ _ _ (swap pivot left pivot right) (scale _ _ costs))))

end Inequality.Ramification.Reference

open Lean Inequality.Ramification.Reference in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.balanced)] (include_str "proof.json")
  Compare.check [(`Transported.balanced, ``balanced)]

open Lean in
run_cmd do
  unless (← collectAxioms ``Transported.balanced).isEmpty do
    throwError "Unexpected axiom in the balanced product proof"
