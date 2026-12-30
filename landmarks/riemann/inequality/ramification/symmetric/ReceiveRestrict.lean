import Receive
import Compare

namespace Inequality.Ramification.Reference

theorem intertwine (A B L : Type u) (ambient : A → A → A) (small : B → B → B)
    (left : A → L → L) (right : L → B → L) (eq : L → L → Prop)
    (chain : ∀ i j k, eq i j → eq j k → eq i k)
    (push : ∀ a i j, eq i j → eq (left a i) (left a j))
    (pull : ∀ x i j, eq i j → eq (right i x) (right j x))
    (assocA : ∀ a b l, eq (left (ambient a b) l) (left a (left b l)))
    (mixed : ∀ a l y, eq (left a (right l y)) (right (left a l) y))
    (assocB : ∀ l x y, eq (right (right l x) y) (right l (small x y)))
    (l : L) (a b : A) (x y : B)
    (ha : eq (left a l) (right l x)) (hb : eq (left b l) (right l y)) :
    eq (left (ambient a b) l) (right l (small x y)) :=
  chain _ _ _ (assocA a b l) (chain _ _ _ (push a _ _ hb)
    (chain _ _ _ (mixed a l y) (chain _ _ _ (pull y _ _ ha) (assocB l x y))))

end Inequality.Ramification.Reference

open Lean Inequality.Ramification.Reference in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.intertwine)] (include_str "restrict.json")
  Compare.check [(`Transported.intertwine, ``intertwine)]
