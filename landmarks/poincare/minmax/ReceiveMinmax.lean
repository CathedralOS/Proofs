import Receive
import Compare
import Lean.Util.CollectAxioms

namespace Poincare.Width.Minmax.Reference
universe u v

theorem slice_bound (A B : Type u) (K R : Type v) (before : A → K → R) (after : B → K → R)
    (le : R → R → Prop) (adjust : R → R)
    (trans : ∀ x y z, le x y → le y z → le x z)
    (mono : ∀ x y, le x y → le (adjust x) (adjust y))
    (source : A) (target : B) (budget : R)
    (near : ∀ k, le (before source k) budget)
    (deform : ∀ k, le (after target k) (adjust (before source k))) (k : K) :
    le (after target k) (adjust budget) :=
  trans _ _ _ (deform k) (mono _ _ (near k))

theorem family_bound (A B : Type u) (K R E : Type v) (before : A → K → R) (after : B → K → R)
    (le : R → R → Prop) (adjust : E → R → R) (budget ceiling : E → R) (width : R)
    (trans : ∀ x y z, le x y → le y z → le x z)
    (mono : ∀ e x y, le x y → le (adjust e x) (adjust e y))
    (choose : E → A) (replace : E → A → B)
    (near : ∀ e k, le (before (choose e) k) (budget e))
    (deform : ∀ e a k, le (after (replace e a) k) (adjust e (before a k)))
    (upper : ∀ b z, (∀ k, le (after b k) z) → le width z)
    (fits : ∀ e, le (adjust e (budget e)) (ceiling e)) (e : E) :
    le width (ceiling e) :=
  trans _ _ _ (upper (replace e (choose e)) _
    (slice_bound A B K R before after le (adjust e) trans (mono e) (choose e)
      (replace e (choose e)) (budget e) (near e) (deform e (choose e)))) (fits e)

theorem minmax_bound (A B : Type u) (K R E : Type v) (before : A → K → R) (after : B → K → R)
    (le : R → R → Prop) (adjust : E → R → R) (budget ceiling : E → R) (width : R)
    (trans : ∀ x y z, le x y → le y z → le x z)
    (mono : ∀ e x y, le x y → le (adjust e x) (adjust e y))
    (choose : E → A) (replace : E → A → B)
    (near : ∀ e k, le (before (choose e) k) (budget e))
    (deform : ∀ e a k, le (after (replace e a) k) (adjust e (before a k)))
    (upper : ∀ b z, (∀ k, le (after b k) z) → le width z)
    (fits : ∀ e, le (adjust e (budget e)) (ceiling e))
    (goal : R) (close : ∀ x, (∀ e, le x (ceiling e)) → le x goal) : le width goal :=
  close width (family_bound A B K R E before after le adjust budget ceiling width
    trans mono choose replace near deform upper fits)

end Poincare.Width.Minmax.Reference

open Lean Poincare.Width.Minmax.Reference in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.slice_bound), (5, `Transported.family_bound),
    (6, `Transported.minmax_bound)] (include_str "minmax.json")
  Compare.check [(`Transported.slice_bound, ``slice_bound), (`Transported.family_bound, ``family_bound),
    (`Transported.minmax_bound, ``minmax_bound)]

open Lean in
run_cmd do
  unless (← collectAxioms ``Transported.minmax_bound).isEmpty do
    throwError "Unexpected axiom in the min-max comparison"
