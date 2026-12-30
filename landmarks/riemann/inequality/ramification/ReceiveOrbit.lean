import Receive
import Compare

namespace Inequality.Ramification.Reference

theorem next_slot (I : Type u) (V : Type v) (same : V → V → Prop)
    (next : I → I) (x y : I → V) (reverse : ∀ a b, same a b → same b a)
    (chain : ∀ a b c, same a b → same b c → same a c)
    (sx : ∀ i, same (x (next i)) (x i)) (sy : ∀ i, same (y (next i)) (y i))
    (i : I) (agree : same (x i) (y i)) : same (x (next i)) (y (next i)) :=
  chain _ _ _ (sx i) (chain _ _ _ agree (reverse _ _ (sy i)))

theorem orbit_unique (I : Type u) (V : Type v) (same : V → V → Prop)
    (next : I → I) (x y : I → V) (reverse : ∀ a b, same a b → same b a)
    (chain : ∀ a b c, same a b → same b c → same a c)
    (sx : ∀ i, same (x (next i)) (x i)) (sy : ∀ i, same (y (next i)) (y i))
    (origin : I) (walk : same (x origin) (y origin) →
      (∀ i, same (x i) (y i) → same (x (next i)) (y (next i))) → ∀ i, same (x i) (y i))
    (start : same (x origin) (y origin)) (j : I) : same (x j) (y j) :=
  walk start (next_slot I V same next x y reverse chain sx sy) j

theorem joint_preimage (V : Type u) (same : V → V → Prop) (A B U : V → V)
    (chain : ∀ a b c, same a b → same b c → same a c)
    (congruent : ∀ (f : V → V) a b, same a b → same (f a) (f b))
    (commute : ∀ v, same (B (U v)) (U (B v)))
    (x y : V) (project : same (A (U x)) x) (prior : same (B y) x) : same (A (B (U y))) x :=
  chain _ _ _ (congruent A _ _ (chain _ _ _ (commute y) (congruent U _ _ prior))) project

end Inequality.Ramification.Reference

open Lean Inequality.Ramification.Reference in
run_meta do
  liftM <| Receive.declareModule
    [(4, `Transported.next_slot), (5, `Transported.orbit_unique), (6, `Transported.joint_preimage)]
    (include_str "proof.json")
  Compare.check [(`Transported.next_slot, ``next_slot), (`Transported.orbit_unique, ``orbit_unique),
    (`Transported.joint_preimage, ``joint_preimage)]
