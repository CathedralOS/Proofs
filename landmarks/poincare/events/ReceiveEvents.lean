import Receive
import Compare
import Lean.Util.CollectAxioms

namespace Poincare.Width.Reference
universe u

theorem event_gap (J R : Type u) (start stop : J → R) (le lt : R → R → Prop)
    (absurd : Prop) (exclude : ∀ x y, lt x y → le y x → absurd)
    (split : ∀ i j, ∀ Q : Prop, (le (stop j) (start i) → Q) → (le (stop i) (stop j) → Q) → Q)
    (i j : J) (after : lt (start i) (stop j)) (before : lt (stop j) (stop i)) : absurd :=
  split i j absurd (exclude (start i) (stop j) after) (exclude (stop j) (stop i) before)

theorem event_step (J R : Type u) (start stop : J → R) (zero horizon : R)
    (le lt : R → R → Prop) (absurd : Prop) (bound : R → Prop)
    (exclude : ∀ x y, lt x y → le y x → absurd)
    (split : ∀ i j, ∀ Q : Prop, (le (stop j) (start i) → Q) → (le (stop i) (stop j) → Q) → Q)
    (lower : ∀ i, le zero (start i)) (ordered : ∀ i, le (start i) (stop i))
    (upper : ∀ i, le (stop i) horizon)
    (slab : ∀ a b, le zero a → le a b → le b horizon →
      (∀ j, lt a (stop j) → lt (stop j) b → absurd) → bound a → bound b)
    (i : J) : bound (start i) → bound (stop i) :=
  slab (start i) (stop i) (lower i) (ordered i) (upper i)
    (event_gap J R start stop le lt absurd exclude split i)

theorem final_gap (J R : Type u) (stop : J → R) (last horizon : R)
    (le lt : R → R → Prop) (absurd : Prop)
    (exclude : ∀ x y, lt x y → le y x → absurd)
    (latest : ∀ j, le (stop j) last) (j : J) (after : lt last (stop j))
    (_before : lt (stop j) horizon) : absurd :=
  exclude last (stop j) after (latest j)

theorem event_bound (J R : Type u) (start stop : J → R) (zero last horizon : R)
    (le lt : R → R → Prop) (absurd : Prop) (bound : R → Prop)
    (exclude : ∀ x y, lt x y → le y x → absurd)
    (split : ∀ i j, ∀ Q : Prop, (le (stop j) (start i) → Q) → (le (stop i) (stop j) → Q) → Q)
    (lower : ∀ i, le zero (start i)) (ordered : ∀ i, le (start i) (stop i))
    (upper : ∀ i, le (stop i) horizon) (latest : ∀ j, le (stop j) last)
    (left : le zero last) (right : le last horizon) (refl : le horizon horizon)
    (induct : ∀ P : R → Prop, P zero → (∀ i, P (start i) → P (stop i)) → P last)
    (initial : bound zero)
    (slab : ∀ a b, le zero a → le a b → le b horizon →
      (∀ j, lt a (stop j) → lt (stop j) b → absurd) → bound a → bound b) : bound horizon :=
  slab last horizon left right refl
    (final_gap J R stop last horizon le lt absurd exclude latest)
    (induct bound initial
      (event_step J R start stop zero horizon le lt absurd bound exclude split lower ordered upper slab))

end Poincare.Width.Reference

open Lean Poincare.Width.Reference in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.event_gap), (5, `Transported.event_step),
    (6, `Transported.final_gap), (7, `Transported.event_bound)] (include_str "events.json")
  Compare.check [(`Transported.event_gap, ``event_gap), (`Transported.event_step, ``event_step),
    (`Transported.final_gap, ``final_gap), (`Transported.event_bound, ``event_bound)]

open Lean in
run_cmd do
  unless (← collectAxioms ``Transported.event_bound).isEmpty do
    throwError "Unexpected axiom in event propagation"
