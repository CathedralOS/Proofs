import Receive
import Compare

namespace Inequality.Ramification.Reference

theorem exchange_entry (R : Type u) (mul : R → R → R) (le : R → R → Prop)
    (chain : ∀ x y z, le x y → le y z → le x z)
    (assoc : ∀ x y z, le (mul x (mul y z)) (mul (mul x y) z))
    (pivot entry replaced old incoming : R)
    (cancel : ∀ x y, le (mul pivot x) (mul pivot y) → le x y)
    (scale : ∀ x y, le x y → le (mul x old) (mul y old))
    (cramer : le (mul pivot entry) replaced)
    (check : le (mul replaced old) (mul pivot incoming)) : le (mul entry old) incoming :=
  cancel _ _ (chain _ _ _ (assoc pivot entry old)
    (chain _ _ _ (scale _ _ cramer) check))

theorem exchange_budget (R : Type u) (mul : R → R → R) (le : R → R → Prop)
    (chain : ∀ x y z, le x y → le y z → le x z)
    (fee pivot weight candidate cost : R)
    (left : ∀ x y, le x y → le (mul fee x) (mul fee y))
    (right : ∀ x y, le x y → le (mul x cost) (mul y cost))
    (cancel : ∀ x y, le (mul x weight) (mul y weight) → le x y)
    (start : le (mul (mul fee candidate) weight) (mul fee (mul candidate weight)))
    (regroup : le (mul fee (mul pivot cost)) (mul (mul fee pivot) cost))
    (swap : le (mul weight cost) (mul cost weight))
    (budget : le (mul fee pivot) weight)
    (maximum : le (mul candidate weight) (mul pivot cost)) : le (mul fee candidate) cost :=
  cancel _ _ (chain _ _ _ start (chain _ _ _ (left _ _ maximum)
    (chain _ _ _ regroup (chain _ _ _ (right _ _ budget) swap))))

end Inequality.Ramification.Reference

open Lean Inequality.Ramification.Reference in
run_meta do
  liftM <| Receive.declareModule
    [(4, `Transported.exchange_entry), (5, `Transported.exchange_budget)] (include_str "exchange.json")
  Compare.check [(`Transported.exchange_entry, ``exchange_entry),
    (`Transported.exchange_budget, ``exchange_budget)]
