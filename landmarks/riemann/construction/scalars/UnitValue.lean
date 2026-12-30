import Receive
import Compare

namespace Quadratic.Level.Reference

theorem unit_value (K : Type u) (R : Type v) (mul : K → K → K)
    (prod : R → R → R) (one : R) (value : K → R)
    (eq : K → K → Prop) (same : R → R → Prop)
    (chain : ∀ x y t, same x y → same y t → same x t)
    (right : ∀ x, same x (prod x one))
    (replace : ∀ x y t, same y t → same (prod x y) (prod x t))
    (morph : ∀ x y, same (prod (value x) (value y)) (value (mul x y)))
    (congr : ∀ x y, eq x y → same (value x) (value y))
    (z a b : K) (unit : same one (value b)) (presentation : eq (mul z b) a) :
    same (value z) (value a) :=
  chain _ _ _ (right _) (chain _ _ _ (replace _ _ _ unit)
    (chain _ _ _ (morph _ _) (congr _ _ presentation)))

end Quadratic.Level.Reference

open Lean Quadratic.Level.Reference in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.unit_value)] (include_str "valuation.json")
  Compare.check [(`Transported.unit_value, ``unit_value)]
