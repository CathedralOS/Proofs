import Receive
import Compare

namespace Inequality.Ramification.Reference

theorem pivot (A I : Type u) (add : A → A → A) (zero : A) (sum : (I → A) → A)
    (eq : A → A → Prop) (chain : ∀ a b c, eq a b → eq b c → eq a c)
    (reverse : ∀ a b, eq a b → eq b a)
    (left : ∀ a b c, eq b c → eq (add a b) (add a c))
    (cancel : ∀ a b c, eq (add a c) (add b c) → eq a b)
    (congr : ∀ f g : I → A, (∀ i, eq (f i) (g i)) → eq (sum f) (sum g))
    (x y : A) (f g : I → A) (hx : eq (add x (sum f)) zero)
    (hy : eq (add y (sum g)) zero) (agree : ∀ i, eq (f i) (g i)) : eq x y :=
  cancel x y (sum g) (chain _ _ _ (left _ _ _ (reverse _ _ (congr f g agree)))
    (chain _ _ _ hx (reverse _ _ hy)))

end Inequality.Ramification.Reference

open Lean Inequality.Ramification.Reference in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.pivot)] (include_str "pivot.json")
  Compare.check [(`Transported.pivot, ``pivot)]
