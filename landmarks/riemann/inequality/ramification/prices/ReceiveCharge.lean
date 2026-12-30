import Receive
import Compare

namespace Inequality.Ramification.Reference

theorem pool_costs (A I : Type u) (mul : A → A → A) (power : A → I → A) (one : A)
    (le : A → A → Prop) (within : I → I → Prop)
    (chain : ∀ a b c, le a b → le b c → le a c)
    (raise : ∀ a i n, le one a → within i n → le (power a i) (power a n))
    (join : ∀ a b c d, le a c → le b d → le (mul a b) (mul c d))
    (distribute : ∀ a b n, le (mul (power a n) (power b n)) (power (mul a b) n))
    (repeat_bound : ∀ a b n, le a b → le (power a n) (power b n))
    (x y limit : A) (i j n : I)
    (high_x : le one x) (high_y : le one y) (count_x : within i n) (count_y : within j n)
    (cost : le (mul x y) limit) :
    le (mul (power x i) (power y j)) (power limit n) :=
  chain _ _ _ (join _ _ _ _ (raise x i n high_x count_x) (raise y j n high_y count_y))
    (chain _ _ _ (distribute x y n) (repeat_bound _ _ n cost))

end Inequality.Ramification.Reference

open Lean Inequality.Ramification.Reference in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.pool_costs)] (include_str "charge.json")
  Compare.check [(`Transported.pool_costs, ``pool_costs)]
