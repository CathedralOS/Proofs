import Receive
import Compare

namespace Quadratic.Level.Reference

theorem norm_coordinate (G H : Type u)
    (first second : G → H) (mul : H → H → H) (one : H)
    (equal : G → G → Prop) (same : H → H → Prop)
    (both : ∀ x y, same (first x) (first y) → same (second x) (second y) → equal x y)
    (trans : ∀ a b c, same a b → same b c → same a c)
    (reverse : ∀ a b, same a b → same b a)
    (right : ∀ a b c, same a b → same (mul a c) (mul b c))
    (cancel : ∀ a b c, same (mul a b) (mul a c) → same b c)
    (x y : G) (hx : same (mul (first x) (second x)) one)
    (hy : same (mul (first y) (second y)) one) (h : same (first x) (first y)) :
    equal x y :=
  both x y h (cancel _ _ _ (trans _ _ _ hx (reverse _ _ (trans _ _ _ (right _ _ _ h) hy))))

end Quadratic.Level.Reference

open Lean Quadratic.Level.Reference in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.norm_coordinate)] (include_str "proof.json")
  Compare.check [(`Transported.norm_coordinate, ``norm_coordinate)]
