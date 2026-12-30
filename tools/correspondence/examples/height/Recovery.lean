import Init.Prelude

namespace Determinant

/-- Recover the unscaled determinant by first undoing the scale and then
changing the form. Only the scale needs an inverse. -/
theorem recover {Family : Type u} {Cost : Type w}
    (mul : Family → Family → Family) (add : Cost → Cost → Cost)
    (same : Family → Family → Prop) (height : Family → Cost → Prop)
    (combine : ∀ x y a b, height x a → height y b → height (mul x y) (add a b))
    (move : ∀ x y a, same x y → height x a → height y a)
    (undo : ∀ x y z, same (mul x y) z → ∀ t, same (mul x (mul y t)) (mul z t))
    (one : Family) (unit : ∀ x, same (mul one x) x)
    (scale inverse twisted ratio original : Family)
    (index denominator volume : Cost)
    (cancel : same (mul inverse scale) one)
    (change : same (mul twisted ratio) original)
    (integral : height (mul scale twisted) index)
    (price : height inverse denominator) (comparison : height ratio volume) :
    height original (add (add denominator index) volume) := by
  let subtotal := add denominator index
  have charged := combine _ _ _ _ price integral
  have regroup := undo _ _ _ cancel twisted
  have cleared := move _ _ subtotal regroup charged
  have localHeight := move _ _ subtotal (unit twisted) cleared
  have converted := combine _ _ _ _ localHeight comparison
  exact move _ _ _ change converted

end Determinant
