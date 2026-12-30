import Receive
import Compare

namespace Inequality.Ramification.Reference

theorem gram_right (A : Type u) (mul : A → A → A) (adj : A → A) (eq : A → A → Prop)
    (chain : ∀ x y z, eq x y → eq y z → eq x z)
    (reverse : ∀ x y, eq x y → eq y x)
    (left : ∀ x y z, eq y z → eq (mul x y) (mul x z))
    (right : ∀ x y z, eq x y → eq (mul x z) (mul y z))
    (assoc : ∀ x y z, eq (mul (mul x y) z) (mul x (mul y z)))
    (flip : ∀ x y, eq (adj (mul x y)) (mul (adj y) (adj x)))
    (a c : A) :
    eq (mul (adj (mul a c)) (mul a c)) (mul (adj c) (mul (mul (adj a) a) c)) :=
  chain _ _ _ (right _ _ _ (flip a c))
    (chain _ _ _ (assoc _ _ _) (left _ _ _ (reverse _ _ (assoc _ _ _))))

theorem replace_frame (A : Type u) (mul : A → A → A) (adj : A → A) (eq : A → A → Prop)
    (chain : ∀ x y z, eq x y → eq y z → eq x z)
    (reverse : ∀ x y, eq x y → eq y x)
    (left : ∀ x y z, eq y z → eq (mul x y) (mul x z))
    (right : ∀ x y z, eq x y → eq (mul x z) (mul y z))
    (assoc : ∀ x y z, eq (mul (mul x y) z) (mul x (mul y z)))
    (flip : ∀ x y, eq (adj (mul x y)) (mul (adj y) (adj x)))
    (a b c : A) (same : eq (mul (adj a) a) (mul (adj b) b)) :
    eq (mul (adj (mul a c)) (mul a c)) (mul (adj (mul b c)) (mul b c)) :=
  chain _ _ _ (gram_right A mul adj eq chain reverse left right assoc flip a c)
    (chain _ _ _ (left _ _ _ (right _ _ _ same))
      (reverse _ _ (gram_right A mul adj eq chain reverse left right assoc flip b c)))

end Inequality.Ramification.Reference

open Lean Inequality.Ramification.Reference in
run_meta do
  liftM <| Receive.declareModule
    [(4, `Transported.gram_right), (5, `Transported.replace_frame)] (include_str "frame.json")
  Compare.check [(`Transported.gram_right, ``gram_right), (`Transported.replace_frame, ``replace_frame)]
