import Receive
import Compare

namespace Inequality.Ramification.Reference

theorem shear_row (R A V : Type u)
    (add : A → A → A) (scale : R → A → A) (apply : A → V)
    (plus : V → V → V) (act : R → V → V)
    (same : V → V → Prop) (inside : V → Prop)
    (transfer : ∀ x y, same x y → inside y → inside x)
    (add_map : ∀ r s, same (apply (add r s)) (plus (apply r) (apply s)))
    (scale_map : ∀ c r, same (apply (scale c r)) (act c (apply r)))
    (closed : ∀ x y, inside x → inside y → inside (plus x y))
    (stable : ∀ c x, inside x → inside (act c x))
    (row pivot : A) (coeff : R) (good : inside (apply row)) (base : inside (apply pivot)) :
    inside (apply (add row (scale coeff pivot))) :=
  transfer _ _ (add_map row (scale coeff pivot))
    (closed _ _ good (transfer _ _ (scale_map coeff pivot) (stable coeff (apply pivot) base)))

end Inequality.Ramification.Reference

open Lean Inequality.Ramification.Reference in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.shear_row)] (include_str "eliminate.json")
  Compare.check [(`Transported.shear_row, ``shear_row)]
