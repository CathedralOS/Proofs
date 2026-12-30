import Receive
import Compare

namespace Inequality.Ramification.Reference

theorem entry_bound (R I : Type u)
    (mul : R → R → R) (one : R) (le : R → R → Prop)
    (chain : ∀ x y z, le x y → le y z → le x z)
    (cancel : ∀ d x y, le one d → le (mul d x) (mul d y) → le x y)
    (unit : ∀ d, le d (mul d one))
    (det : R) (entry replaced : I → R) (identity : le one det)
    (cramer : ∀ i, le (mul det (entry i)) (replaced i))
    (maximum : ∀ i, le (replaced i) det) (i : I) : le (entry i) one :=
  cancel _ _ _ identity (chain _ _ _ (cramer i) (chain _ _ _ (maximum i) (unit det)))

theorem maximal_inverse (R I : Type u) (Goal : Prop)
    (mul : R → R → R) (one : R) (le : R → R → Prop)
    (chain : ∀ x y z, le x y → le y z → le x z)
    (cancel : ∀ d x y, le one d → le (mul d x) (mul d y) → le x y)
    (unit : ∀ d, le d (mul d one))
    (det fee cost : R) (entry replaced : I → R) (identity : le one det)
    (budget : le (mul det fee) one) (inverse : le one (mul det cost))
    (cramer : ∀ i, le (mul det (entry i)) (replaced i))
    (maximum : ∀ i, le (replaced i) det)
    (accept : le fee cost → (∀ i, le (entry i) one) → Goal) : Goal :=
  accept (cancel _ _ _ identity (chain _ _ _ budget inverse))
    (entry_bound R I mul one le chain cancel unit det entry replaced identity cramer maximum)

end Inequality.Ramification.Reference

open Lean Inequality.Ramification.Reference in
run_meta do
  liftM <| Receive.declareModule
    [(4, `Transported.entry_bound), (5, `Transported.maximal_inverse)] (include_str "maximal.json")
  Compare.check [(`Transported.entry_bound, ``entry_bound), (`Transported.maximal_inverse, ``maximal_inverse)]
