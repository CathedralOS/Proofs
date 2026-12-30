import Compare
import Receive

namespace Poincare.Prune.Reference
universe u v
variable (S : Type u) (A N : Type v) (rank : S → N) (succ : N → N)
    (eq lt : N → N → Prop) (good : S → Prop) (leaf : S → A → Prop)
    (next : S → A → S) (split : S → A → Prop) (trace : S → N → Prop)
    (smaller : ∀ r s, eq (succ r) s → lt r s)
    (lengths : ∀ x m n, eq m n → trace x m → trace x n)
    (count : ∀ x a, leaf x a → eq (succ (rank (next x a))) (rank x))
    (preserve : ∀ x a, good x → leaf x a → good (next x a))
    (realize : ∀ x a, good x → leaf x a → split x a)
    (join : ∀ x a n, split x a → trace (next x a) n → trace x (succ n))
    (done : S → Prop)
    (stop : ∀ x, good x → done x → trace x (rank x))
    (pick : ∀ x, good x → ∀ P : Prop, (done x → P) → (∀ a, leaf x a → P) → P)

include smaller lengths count preserve realize join in
theorem prepend (x : S) (valid : good x)
    (ih : ∀ y, lt (rank y) (rank x) → good y → trace y (rank y))
    (a : A) (active : leaf x a) : trace x (rank x) :=
  lengths x (succ (rank (next x a))) (rank x) (count x a active)
    (join x a (rank (next x a)) (realize x a valid active)
      (ih (next x a) (smaller (rank (next x a)) (rank x) (count x a active))
        (preserve x a valid active)))

include smaller lengths count preserve realize join stop pick in
theorem choose_cut (x : S) (valid : good x)
    (ih : ∀ y, lt (rank y) (rank x) → good y → trace y (rank y)) : trace x (rank x) :=
  pick x valid (trace x (rank x)) (stop x valid)
    (prepend S A N rank succ eq lt good leaf next split trace
      smaller lengths count preserve realize join x valid ih)

include smaller lengths count preserve realize join stop pick in
theorem prune (induction : ∀ P : S → N → Prop,
    (∀ x, good x → (∀ y, lt (rank y) (rank x) → good y → P y (rank y)) → P x (rank x)) →
      ∀ s, good s → P s (rank s)) (root : S) (valid : good root) : trace root (rank root) :=
  induction trace (choose_cut S A N rank succ eq lt good leaf next split trace
    smaller lengths count preserve realize join done stop pick) root valid

end Poincare.Prune.Reference

open Lean Poincare.Prune.Reference in
run_meta do
  let input := include_str "prune.json"
  liftM <| Receive.declareModule [
    (4, `Transported.prepend), (5, `Transported.choose_cut), (6, `Transported.prune)] input
  Compare.check [
    (`Transported.prepend, ``prepend), (`Transported.choose_cut, ``choose_cut),
    (`Transported.prune, ``prune)]
