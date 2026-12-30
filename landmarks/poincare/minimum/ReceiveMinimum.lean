import Receive
import Compare
import Lean.Util.CollectAxioms

namespace Poincare.Width.Scalar.Reference

theorem minimum_growth (R : Type u) (mul : R → R → R) (scale : R → R) (zero : R)
    (lt le : R → R → Prop) (absurd : Prop)
    (chain : ∀ x y z, lt x y → lt y z → lt x z)
    (reverse_right : ∀ x y t, lt x y → lt t zero → lt (mul y t) (mul x t))
    (reverse_left : ∀ x y t, lt x y → lt t zero → lt (mul t y) (mul t x))
    (positive : ∀ x y, lt x y → lt (scale x) (scale y))
    (compose : ∀ x y z, le x y → le y z → le x z)
    (exclude : ∀ x y, lt x y → le y x → absurd)
    (x b rate : R) (below : lt x b) (negative : lt b zero)
    (growth : le (scale (mul x x)) rate) (contact : le rate (scale (mul b b))) : absurd :=
  exclude _ _ (positive _ _
    (chain _ _ _ (reverse_right x b b below negative)
      (reverse_left x b x below (chain _ _ _ below negative))))
    (compose _ _ _ growth contact)

end Poincare.Width.Scalar.Reference

open Lean Poincare.Width.Scalar.Reference in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.minimum_growth)] (include_str "minimum.json")
  Compare.check [(`Transported.minimum_growth, ``minimum_growth)]

open Lean in
run_cmd do
  unless (← collectAxioms ``Transported.minimum_growth).isEmpty do
    throwError "Unexpected axiom in the scalar comparison"
