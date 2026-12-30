import Init.Prelude

namespace Euler

/-- Freshness justifies the product equation. Membership supplies the new factor. -/
theorem insertStep {X : Type u} {I S : Type w}
    (mul : X → X → X) (rel : X → X → Prop)
    (add : I → S → S) (member : I → Prop) (fresh : I → S → Prop)
    (product : (I → X) → S → X)
    (move : ∀ (Q : X → Prop) x y, rel x y → Q y → Q x)
    (insertProduct : ∀ g i t, fresh i t → rel (product g (add i t)) (mul (g i) (product g t)))
    (f : I → X) (P : X → Prop) (closed : ∀ x y, P x → P y → P (mul x y))
    (each : ∀ j, member j → P (f j))
    (i : I) (s : S) (hi : member i) (absent : fresh i s) (prior : P (product f s)) :
    P (product f (add i s)) := by
  have combined := closed (f i) (product f s) (each i hi) prior
  exact move P _ _ (insertProduct f i s absent) combined

/-- Take the structural induction motive to be P applied to the product. -/
theorem productInduction {X : Type u} {I S : Type w}
    (one : X) (mul : X → X → X) (rel : X → X → Prop)
    (empty : S) (add : I → S → S) (target : S)
    (member : I → Prop) (fresh : I → S → Prop)
    (product : (I → X) → S → X)
    (move : ∀ (Q : X → Prop) x y, rel x y → Q y → Q x)
    (emptyProduct : ∀ g, rel (product g empty) one)
    (insertProduct : ∀ g i t, fresh i t → rel (product g (add i t)) (mul (g i) (product g t)))
    (structural : ∀ (value : S → X) (Q : X → Prop), Q (value empty) →
      (∀ i t, member i → fresh i t → Q (value t) → Q (value (add i t))) → Q (value target))
    (f : I → X) (P : X → Prop) (closed : ∀ x y, P x → P y → P (mul x y))
    (unit : P one) (each : ∀ i, member i → P (f i)) :
    P (product f target) := by
  have base := move P _ _ (emptyProduct f) unit
  have step := insertStep mul rel add member fresh product move insertProduct f P closed each
  exact structural (product f) P base step

end Euler
