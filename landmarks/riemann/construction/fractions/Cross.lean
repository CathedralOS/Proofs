import Receive
import Compare

namespace Quadratic.Level.Reference

theorem cross_fraction (X : Type u) (mul : X → X → X) (same : X → X → Prop)
    (regular : X → Prop)
    (trans : ∀ i j k, same i j → same j k → same i k)
    (rotate : ∀ i j k, same (mul (mul i j) k) (mul (mul i k) j))
    (right : ∀ i j k, same i j → same (mul i k) (mul j k))
    (cancel : ∀ i j k, regular k → same (mul i k) (mul j k) → same i j)
    (r x y a b : X) (hy : regular y)
    (eq : same (mul r y) x) (cross : same (mul x b) (mul a y)) :
    same (mul r b) a :=
  cancel _ _ _ hy (trans _ _ _ (rotate _ _ _) (trans _ _ _ (right _ _ _ eq) cross))

end Quadratic.Level.Reference

open Lean Quadratic.Level.Reference in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.cross_fraction)] (include_str "proof.json")
  Compare.check [(`Transported.cross_fraction, ``cross_fraction)]
