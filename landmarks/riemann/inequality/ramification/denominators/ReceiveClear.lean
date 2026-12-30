import Receive
import Compare

namespace Inequality.Ramification.Reference

theorem clear_product (A : Type u) (m : A → A → A) (eq : A → A → Prop)
    (chain : ∀ a b c, eq a b → eq b c → eq a c)
    (left : ∀ a b c, eq b c → eq (m a b) (m a c))
    (assoc : ∀ a b c, eq (m (m a b) c) (m a (m b c)))
    (swap : ∀ a b c, eq (m a (m b c)) (m b (m a c)))
    (collect : ∀ a b c, eq (m a (m b c)) (m (m a b) c))
    (r s x y q : A)
    (cancel : ∀ a b, eq (m r a) (m r b) → eq a b)
    (divisible : eq (m r y) (m (m r (m s r)) q)) :
    eq (m x y) (m s (m (m r x) q)) :=
  chain _ _ _ (left _ _ _ (cancel _ _ (chain _ _ _ divisible
    (chain _ _ _ (assoc _ _ _) (left _ _ _ (assoc _ _ _))))))
    (chain _ _ _ (swap _ _ _) (left _ _ _ (chain _ _ _ (swap _ _ _) (collect _ _ _))))

end Inequality.Ramification.Reference

open Lean Inequality.Ramification.Reference in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.clear_product)] (include_str "clear.json")
  Compare.check [(`Transported.clear_product, ``clear_product)]
