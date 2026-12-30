import Receive
import Compare
import Lean.Util.CollectAxioms

namespace Poincare.Cone.Reference
universe u v

theorem retract_ray (E : Type u) (F : Type v) (A : Type u) (B : Type v)
    (draw : A → E) (place : B → F) (turn : A → B) (undo : B → A)
    (forward : E → F) (back : F → E)
    (same : A → A → Prop) (left : E → E → Prop) (right : F → F → Prop)
    (chain : ∀ x y z, left x y → left y z → left x z)
    (apply_back : ∀ x y, right x y → left (back x) (back y))
    (apply_draw : ∀ a c, same a c → left (draw a) (draw c))
    (cancel : ∀ a, same (undo (turn a)) a)
    (outward : ∀ a, right (forward (draw a)) (place (turn a)))
    (inward : ∀ b, left (back (place b)) (draw (undo b)))
    (a : A) : left (back (forward (draw a))) (draw a) :=
  chain _ _ _ (apply_back _ _ (outward a))
    (chain _ _ _ (inward (turn a)) (apply_draw _ _ (cancel a)))

end Poincare.Cone.Reference

open Lean Poincare.Cone.Reference in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.retract_ray)] (include_str "rays.json")
  Compare.check [(`Transported.retract_ray, ``retract_ray)]

open Lean in
run_cmd do
  unless (← collectAxioms ``Transported.retract_ray).isEmpty do
    throwError "Unexpected axiom in radial cancellation"
