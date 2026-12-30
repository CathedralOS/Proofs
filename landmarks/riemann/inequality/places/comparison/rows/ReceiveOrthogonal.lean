import Receive
import Compare

namespace Inequality.Adic.Comparison.Reference

theorem orthogonal_sum (V : Type u) (add : V → V → V) (e H : V → V) (zero : V)
    (same perp : V → V → Prop)
    (sum : ∀ a b c, perp a c → perp b c → perp (add a b) c)
    (move : ∀ a b, perp (e a) b → perp a (e b))
    (right : ∀ a b c, same b c → perp a b → perp a c)
    (origin : ∀ a b, same a zero → perp a b)
    (normal : ∀ a b, same (H b) zero → perp (H a) b)
    (k w z : V) (killed : same (e k) zero) (fixed : same (e z) z) (eigen : same (H z) zero) :
    perp (add k (H w)) z :=
  sum _ _ _ (right _ _ _ fixed (move _ _ (origin _ _ killed))) (normal _ _ eigen)

end Inequality.Adic.Comparison.Reference

open Lean Inequality.Adic.Comparison.Reference in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.orthogonal_sum)] (include_str "proof.json")
  Compare.check [(`Transported.orthogonal_sum, ``orthogonal_sum)]
