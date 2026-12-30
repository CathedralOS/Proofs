import Receive
import Compare

namespace Inequality.Ramification.Reference

theorem move_right (H : Type u) (eq : H → H → Prop) (mul : H → H → H) (inv : H → H)
    (chain : ∀ a b c, eq a b → eq b c → eq a c)
    (assoc : ∀ a b c, eq (mul (mul a b) c) (mul a (mul b c)))
    (solve : ∀ a b c, eq (mul a b) c → eq a (mul c (inv b)))
    (a b s t : H) (h : eq (mul a s) (mul b t)) : eq a (mul b (mul t (inv s))) :=
  chain _ _ _ (solve _ _ _ h) (assoc _ _ _)

theorem move_left (H : Type u) (eq : H → H → Prop) (mul : H → H → H) (inv : H → H)
    (chain : ∀ a b c, eq a b → eq b c → eq a c)
    (assoc : ∀ a b c, eq (mul (mul a b) c) (mul a (mul b c)))
    (solve : ∀ a b c, eq a (mul b c) → eq (mul (inv b) a) c)
    (a b x y : H) (h : eq (mul a x) (mul b y)) : eq (mul (mul (inv b) a) x) y :=
  chain _ _ _ (assoc _ _ _) (solve _ _ _ h)

theorem unique_left (H : Type u) (eq : H → H → Prop) (mul : H → H → H) (inv : H → H)
    (one : H) (left level : H → Prop)
    (chain : ∀ a b c, eq a b → eq b c → eq a c)
    (assoc : ∀ a b c, eq (mul (mul a b) c) (mul a (mul b c)))
    (right_rule : ∀ a b c, eq (mul a b) c → eq a (mul c (inv b)))
    (left_rule : ∀ a b c, eq a (mul b c) → eq (mul (inv b) a) c)
    (cancel : ∀ a b, eq (mul (inv b) a) one → eq a b)
    (in_left : ∀ a b, left a → left b → left (mul (inv b) a))
    (in_level : ∀ s t, level s → level t → level (mul t (inv s)))
    (x : H) (free : ∀ g, left g → ∀ k, level k → eq (mul g x) (mul x k) → eq g one)
    (a b s t : H) (ha : left a) (hb : left b) (hs : level s) (ht : level t)
    (h : eq (mul (mul a x) s) (mul (mul b x) t)) : eq a b :=
  cancel a b (free _ (in_left a b ha hb) _ (in_level s t hs ht)
    (move_left H eq mul inv chain assoc left_rule a b x (mul x (mul t (inv s)))
      (chain _ _ _ (move_right H eq mul inv chain assoc right_rule (mul a x) (mul b x) s t h)
        (assoc b x (mul t (inv s))))))

end Inequality.Ramification.Reference

open Lean Inequality.Ramification.Reference in
run_meta do
  liftM <| Receive.declareModule
    [(4, `Transported.move_right), (5, `Transported.move_left), (6, `Transported.unique_left)]
    (include_str "proof.json")
  Compare.check [(`Transported.move_right, ``move_right), (`Transported.move_left, ``move_left),
    (`Transported.unique_left, ``unique_left)]
