import Receive
import Compare

namespace Inequality.Ramification.Reference

theorem conjugate_gap (I : Type u) (R : Type v)
    (le : R → R → Prop) (mul : R → R → R) (one : R)
    (scale quotient bound : I → R) (result : Prop)
    (chain : ∀ a b c, le a b → le b c → le a c)
    (grow : ∀ i y, le one y → le (scale i) (mul (scale i) y))
    (small : ∀ i, le (mul (scale i) (quotient i)) (bound i))
    (exclude : ∀ i, le (scale i) (bound i) → result)
    (i : I) (big : le one (quotient i)) : result :=
  exclude i (chain _ _ _ (grow i (quotient i) big) (small i))

theorem small_multiple (I : Type u) (R : Type v)
    (le : R → R → Prop) (mul : R → R → R) (one : R)
    (scale quotient bound : I → R) (result : Prop)
    (chain : ∀ a b c, le a b → le b c → le a c)
    (grow : ∀ i y, le one y → le (scale i) (mul (scale i) y))
    (small : ∀ i, le (mul (scale i) (quotient i)) (bound i))
    (exclude : ∀ i, le (scale i) (bound i) → result)
    (conjugate : (∀ i, le one (quotient i) → result) → result) : result :=
  conjugate (conjugate_gap I R le mul one scale quotient bound result chain grow small exclude)

end Inequality.Ramification.Reference

open Lean Inequality.Ramification.Reference in
run_meta do
  liftM <| Receive.declareModule
    [(4, `Transported.conjugate_gap), (5, `Transported.small_multiple)] (include_str "gap.json")
  Compare.check [(`Transported.conjugate_gap, ``conjugate_gap),
    (`Transported.small_multiple, ``small_multiple)]
