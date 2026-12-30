import Receive
import Compare

namespace Inequality.Ramification.Reference

theorem preserve_entry (R : Type u) (mul : R → R → R) (le : R → R → Prop)
    (chain : ∀ x y z, le x y → le y z → le x z)
    (assoc : ∀ x y z, le (mul (mul x y) z) (mul x (mul y z)))
    (entry prior pivot correction fee incoming limit : R)
    (scale : ∀ x y, le x y → le (mul pivot x) (mul pivot y))
    (ultrametric : ∀ x, le (mul prior fee) x →
      le (mul (mul pivot correction) fee) x → le (mul entry fee) x)
    (old : le (mul prior fee) limit)
    (old_pivot : le (mul correction fee) incoming)
    (chosen : le (mul pivot incoming) limit) : le (mul entry fee) limit :=
  ultrametric limit old (chain _ _ _ (assoc pivot correction fee)
    (chain _ _ _ (scale _ _ old_pivot) chosen))

end Inequality.Ramification.Reference

open Lean Inequality.Ramification.Reference in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.preserve_entry)] (include_str "sweep.json")
  Compare.check [(`Transported.preserve_entry, ``preserve_entry)]
