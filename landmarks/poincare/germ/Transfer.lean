import Compare
import Receive

namespace Poincare.Germ.Reference
universe u
variable (A B C : Type u) (j : A → B) (lift : B → A) (full : B → C) (half : A → C)
    (same : B → B → Prop) (equal : C → C → Prop)
    (sec : ∀ x, same (j (lift x)) x)
    (chain : ∀ a, equal (half a) (full (j a)))
    (map : ∀ x y, same x y → equal (full x) (full y))
    (join : ∀ x y z, equal x y → equal y z → equal x z)
include sec chain map join

theorem chain_at_lift (x : B) : equal (half (lift x)) (full x) :=
  join _ _ _ (chain (lift x)) (map _ _ (sec x))

theorem transfer_rank (flip : ∀ x y, equal x y → equal y x) (pre : A → A → Prop)
    (cancel : ∀ a b, equal (half a) (half b) → pre a b)
    (restore : ∀ x y, pre (lift x) (lift y) → same x y)
    (x y : B) (h : equal (full x) (full y)) : same x y :=
  restore x y (cancel _ _ (join _ _ _
    (chain_at_lift A B C j lift full half same equal sec chain map join x)
    (join _ _ _ h (flip _ _
      (chain_at_lift A B C j lift full half same equal sec chain map join y)))))

end Poincare.Germ.Reference

open Lean Poincare.Germ.Reference in
run_meta do
  let input := include_str "transfer.json"
  liftM <| Receive.declareModule [
    (4, `Transported.chain_at_lift), (5, `Transported.transfer_rank)] input
  Compare.check [
    (`Transported.chain_at_lift, ``chain_at_lift), (`Transported.transfer_rank, ``transfer_rank)]
