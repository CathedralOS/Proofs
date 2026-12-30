import Init.Prelude

namespace Gap

/-- Any conjugate with quotient at least one contradicts the scale bound.
The second argument of the local proof depends on the first. -/
theorem recover (I : Type u) (R : Type v)
    (le : R → R → Prop) (mul : R → R → R) (one : R)
    (scale quotient bound : I → R) (result : Prop)
    (chain : ∀ a b c, le a b → le b c → le a c)
    (grow : ∀ i y, le one y → le (scale i) (mul (scale i) y))
    (small : ∀ i, le (mul (scale i) (quotient i)) (bound i))
    (exclude : ∀ i, le (scale i) (bound i) → result)
    (conjugate : (∀ i, le one (quotient i) → result) → result) : result :=
  conjugate fun i big =>
    exclude i (chain _ _ _ (grow i _ big) (small i))

end Gap
