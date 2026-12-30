import Receive
import Compare

namespace Inequality.Adic.Comparison.Reference

theorem normal_range (V : Type u) (H J : V → V)
    (zero : V → Prop) (perp : V → V → Prop)
    (commutes : ∀ a, zero (H a) → zero (H (J a)))
    (vanish : ∀ a b, zero a → perp a b)
    (forward : ∀ a b, perp (H a) b → perp a (J b))
    (definite : ∀ a, perp a a → zero a)
    (back : ∀ a b, perp (J b) a → perp (H a) b)
    (x y : V) (killed : zero (H y)) : perp (H x) y :=
  back _ _ (vanish _ _ (definite _ (forward _ _ (vanish _ _ (commutes y killed)))))

end Inequality.Adic.Comparison.Reference

open Lean Inequality.Adic.Comparison.Reference in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.normal_range)] (include_str "proof.json")
  Compare.check [(`Transported.normal_range, ``normal_range)]
