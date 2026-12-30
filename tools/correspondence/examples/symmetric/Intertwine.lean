import Init.Prelude

namespace Restriction

/-- Move the inclusion across the second factor first. The mixed action
law then exposes the first factor without swapping the order of either product. -/
theorem product (X Y M : Type w) (mul : X → X → X) (compose : Y → Y → Y)
    (act : X → M → M) (restrict : M → Y → M) (R : M → M → Prop)
    (trans : ∀ a b c, R a b → R b c → R a c)
    (before : ∀ a v w, R v w → R (act a v) (act a w))
    (after : ∀ b v w, R v w → R (restrict v b) (restrict w b))
    (expand : ∀ a b v, R (act (mul a b) v) (act a (act b v)))
    (commute : ∀ a v y, R (act a (restrict v y)) (restrict (act a v) y))
    (collect : ∀ v x y, R (restrict (restrict v x) y) (restrict v (compose x y)))
    (i : M) (a b : X) (x y : Y)
    (first : R (act a i) (restrict i x)) (second : R (act b i) (restrict i y)) :
    R (act (mul a b) i) (restrict i (compose x y)) :=
  let moveSecond := before a _ _ second
  let moveFirst := after y _ _ first
  let finish := trans _ _ _ moveFirst (collect i x y)
  trans _ _ _ (expand a b i) (trans _ _ _ moveSecond (trans _ _ _ (commute a i y) finish))

end Restriction
