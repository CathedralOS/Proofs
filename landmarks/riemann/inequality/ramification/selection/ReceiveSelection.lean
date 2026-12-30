import Receive
import Compare

namespace Inequality.Ramification.Reference

theorem opposite_test (P V : Type u)
    (opposite : P → P) (same : P → P → Prop)
    (passes : P → V → Prop) (member : P → P → V → Prop)
    (undo : ∀ v, same (opposite (opposite v)) v)
    (transfer : ∀ v q r x, same q r → member v q x → member v r x)
    (second : ∀ v x, passes v x → member v (opposite v) x)
    (v : P) (x : V) (h : passes (opposite v) x) : member (opposite v) v x :=
  transfer _ _ _ _ (undo v) (second (opposite v) x h)

theorem largest_family (P V : Type u)
    (opposite : P → P) (same : P → P → Prop)
    (source : P → V → Prop) (member : P → P → V → Prop) (selected : P → V → Prop)
    (undo : ∀ v, same (opposite (opposite v)) v)
    (transfer : ∀ q r x, same q r → source r x → source q x)
    (transfer_member : ∀ q r v x, same q r → member q v x → member r v x)
    (left : ∀ v x, source (opposite v) x → member (opposite v) v x)
    (right : ∀ v x, source v x → member v v x)
    (both : ∀ v x, member v v x → member v (opposite v) x → selected v x)
    (v : P) (x : V) (h : source v x) : selected v x :=
  both _ _ (right v x h)
    (transfer_member _ _ _ _ (undo v) (left (opposite v) x (transfer _ _ _ (undo v) h)))

end Inequality.Ramification.Reference

open Lean Inequality.Ramification.Reference in
run_meta do
  liftM <| Receive.declareModule
    [(4, `Transported.opposite_test), (5, `Transported.largest_family)] (include_str "selected.json")
  Compare.check [(`Transported.opposite_test, ``opposite_test),
    (`Transported.largest_family, ``largest_family)]
