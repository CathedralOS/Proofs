import Receive
import Compare

namespace Inequality.Short.Reference
variable (R : Type u) (le : R → R → Prop) (mul add : R → R → R) (exp : R → R) (zero : R)
  (chain : ∀ a b c, le a b → le b c → le a c)
  (left : ∀ a b c, le zero a → le b c → le (mul a b) (mul a c))
  (right : ∀ a b c, le a b → le zero c → le (mul a c) (mul b c))
  (positive : ∀ a, le zero (exp a))
  (combine : ∀ a b, le (mul (exp a) (exp b)) (exp (add a b)))

include chain left right positive combine

theorem multiply_bound (k p x c : R) (hk : le zero k) (hp : le k (exp p)) (hx : le x (exp c)) :
    le (mul k x) (exp (add p c)) :=
  chain _ _ _ (left k _ _ hk hx)
    (chain _ _ _ (right _ _ _ hp (positive c)) (combine p c))

theorem normalize_square (k p x c : R) (hk : le zero k) (hp : le k (exp p)) (hx : le x (exp c)) :
    le (mul k (mul k x)) (exp (add p (add p c))) :=
  multiply_bound R le mul add exp zero chain left right positive combine k p _ _ hk hp
    (multiply_bound R le mul add exp zero chain left right positive combine k p x c hk hp hx)

end Inequality.Short.Reference

open Lean Inequality.Short.Reference in
run_meta do
  liftM <| Receive.declareModule
    [(4, `Transported.multiply_bound), (5, `Transported.normalize_square)] (include_str "proof.json")
  Compare.check [(`Transported.multiply_bound, ``multiply_bound),
    (`Transported.normalize_square, ``normalize_square)]
