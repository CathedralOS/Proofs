import Receive
import Compare

namespace Inequality.Ramification.Reference

theorem observe (A : Type u) (add : A → A → A) (zero : A) (f : A → A) (eq : A → A → Prop)
    (chain : ∀ a b c, eq a b → eq b c → eq a c)
    (left : ∀ a b c, eq b c → eq (add a b) (add a c))
    (push : ∀ a b, eq (f (add a b)) (add (f a) (f b)))
    (neutral : ∀ a, eq (add a zero) a)
    (u y : A) (killed : eq (f y) zero) :
    eq (f (add u y)) (f u) :=
  chain _ _ _ (push u y) (chain _ _ _ (left _ _ _ killed) (neutral _))

theorem recover_image (A : Type u) (add : A → A → A) (zero : A) (f : A → A)
    (eq : A → A → Prop)
    (chain : ∀ a b c, eq a b → eq b c → eq a c)
    (reverse : ∀ a b, eq a b → eq b a)
    (left : ∀ a b c, eq b c → eq (add a b) (add a c))
    (apply_f : ∀ a b, eq a b → eq (f a) (f b))
    (push : ∀ a b, eq (f (add a b)) (add (f a) (f b)))
    (neutral : ∀ a, eq (add a zero) a)
    (u v y z : A) (hy : eq (f y) zero) (hz : eq (f z) zero)
    (same : eq (add u y) (add v z)) :
    eq (f u) (f v) :=
  chain _ _ _ (reverse _ _ (observe A add zero f eq chain left push neutral u y hy))
    (chain _ _ _ (apply_f _ _ same) (observe A add zero f eq chain left push neutral v z hz))

end Inequality.Ramification.Reference

open Lean Inequality.Ramification.Reference in
run_meta do
  liftM <| Receive.declareModule
    [(4, `Transported.observe), (5, `Transported.recover_image)] (include_str "cancel.json")
  Compare.check [(`Transported.observe, ``observe), (`Transported.recover_image, ``recover_image)]
