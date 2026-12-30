import Compare
import Receive

namespace Poincare.Collars.Reference
universe u

theorem redirect (T : Type u) (eq : T → T → Prop)
    (flip : ∀ x y, eq x y → eq y x)
    (join : ∀ x y z, eq x y → eq y z → eq x z)
    (a b c d : T) (left : eq a c) (right : eq b d) (h : eq a b) : eq c d :=
  join c a d (flip a c left) (join a b d h right)

theorem restricted_rank (A B C D : Type u) (j : A → B) (P : B → C) (Q : B → D)
    (F : A → C) (G : A → D) (pre : A → A → Prop) (mid : B → B → Prop)
    (out : C → C → Prop) (axis : D → D → Prop)
    (reverse : ∀ x y, out x y → out y x)
    (chain : ∀ x y z, out x y → out y z → out x z)
    (flip : ∀ x y, axis x y → axis y x)
    (join : ∀ x y z, axis x y → axis y z → axis x z)
    (first : ∀ x, out (F x) (P (j x)))
    (second : ∀ x, axis (Q (j x)) (G x))
    (cancel : ∀ x y, out (P x) (P y) → mid x y)
    (map : ∀ x y, mid x y → axis (Q x) (Q y))
    (recover : ∀ x y, axis (G x) (G y) → pre x y)
    (x y : A) (h : out (F x) (F y)) : pre x y :=
  recover x y (redirect D axis flip join _ _ _ _ (second x) (second y)
    (map _ _ (cancel _ _
      (redirect C out reverse chain _ _ _ _ (first x) (first y) h))))

end Poincare.Collars.Reference

open Lean Poincare.Collars.Reference in
run_meta do
  let data := include_str "restrict.json"
  liftM <| Receive.declareModule [
    (4, `Transported.redirect), (5, `Transported.restricted_rank)] data
  Compare.check [
    (`Transported.redirect, ``redirect), (`Transported.restricted_rank, ``restricted_rank)]

namespace Poincare.Collars

universe u

theorem restricted {A B C D : Type u} (j : A → B) (P : B → C) (Q : B → D)
    (F : A → C) (G : A → D)
    (first : ∀ x, F x = P (j x)) (second : ∀ x, Q (j x) = G x)
    (hp : Function.Injective P) (hg : Function.Injective G) : Function.Injective F := by
  intro x y h
  exact Transported.restricted_rank A B C D j P Q F G Eq Eq Eq Eq
    (fun _ _ e => e.symm) (fun _ _ _ e f => e.trans f)
    (fun _ _ e => e.symm) (fun _ _ _ e f => e.trans f)
    first second (fun _ _ e => hp e) (fun _ _ e => congrArg Q e)
    (fun _ _ e => hg e) x y h

end Poincare.Collars
