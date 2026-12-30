import Receive
import Compare

namespace Inequality.Ramification.Reference

theorem row_term (R V J : Type u) (scale : R → V → V)
    (same : V → V → Prop) (inside : V → Prop) (integral : R → Prop)
    (transfer : ∀ x y, same x y → inside y → inside x)
    (stable : ∀ c v, integral c → inside v → inside (scale c v))
    (generator : J → V) (coeff : J → R) (terms : J → V)
    (product : ∀ j, same (terms j) (scale (coeff j) (generator j)))
    (small : ∀ j, integral (coeff j)) (tests : ∀ j, inside (generator j))
    (j : J) : inside (terms j) :=
  transfer _ _ (product j) (stable _ _ (small j) (tests j))

theorem row_span (R V J : Type u) (scale : R → V → V) (sum : (J → V) → V)
    (same : V → V → Prop) (inside : V → Prop) (integral : R → Prop)
    (transfer : ∀ x y, same x y → inside y → inside x)
    (stable : ∀ c v, integral c → inside v → inside (scale c v))
    (closed : ∀ f, (∀ j, inside (f j)) → inside (sum f))
    (row : V) (generator : J → V) (coeff : J → R) (terms : J → V)
    (expansion : same row (sum terms))
    (product : ∀ j, same (terms j) (scale (coeff j) (generator j)))
    (small : ∀ j, integral (coeff j)) (tests : ∀ j, inside (generator j)) : inside row :=
  transfer _ _ expansion (closed terms
    (row_term R V J scale same inside integral transfer stable generator coeff terms product small tests))

end Inequality.Ramification.Reference

open Lean Inequality.Ramification.Reference in
run_meta do
  liftM <| Receive.declareModule
    [(4, `Transported.row_term), (5, `Transported.row_span)] (include_str "span.json")
  Compare.check [(`Transported.row_term, ``row_term), (`Transported.row_span, ``row_span)]
