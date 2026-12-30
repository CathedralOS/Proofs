import Init.Prelude

namespace Cancellation

-- A separate Lean spelling of the cancellation step. The reverse check
-- reads the elaborated proof, including the local equalities.
theorem cancel {X : Type u} (one : X) (mul : X → X → X) (inv : X → X)
    (same : X → X → Prop) (nz : X → Prop)
    (chain : ∀ x y z, same x y → same y z → same x z)
    (right : ∀ x y z, same x y → same (mul x z) (mul y z))
    (left : ∀ x y z, same x y → same (mul z x) (mul z y))
    (assoc : ∀ x y z, same (mul (mul x y) z) (mul x (mul y z)))
    (leftUnit : ∀ x, same x (mul one x)) (rightUnit : ∀ x, same (mul x one) x)
    (inverse : ∀ x, nz x → same (mul (inv x) x) one)
    (a b : X) (hb : nz b) (h : same one (mul a (inv b))) : same b a := by
  have reduce := left (mul (inv b) b) one a (inverse b hb)
  have finish := chain _ _ _ reduce (rightUnit a)
  have regroup := chain _ _ _ (assoc a (inv b) b) finish
  have scale := right one (mul a (inv b)) b h
  exact chain _ _ _ (leftUnit b) (chain _ _ _ scale regroup)

end Cancellation

#print axioms Cancellation.cancel
