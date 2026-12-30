import Euler

namespace Euler

/-- The candidate Euler factor, before specializing to characters and powers. -/
def factor (X : Type u) (I : Type w) (one : X) (sub mul : X → X → X) (inv : X → X)
    (a b : I → X) (i : I) : X :=
  sub one (mul (a i) (inv (b i)))

/-- Apply the single-factor argument only where the estimates hold. -/
theorem atIndex {X : Type u} {I : Type w} (zero one : X) (sub mul : X → X → X) (inv : X → X)
    (rel : X → X → Prop) (nz small large : X → Prop) (F : Prop)
    (introduce : ∀ x, (rel x zero → F) → nz x)
    (refute : ∀ a b, small a → large b → rel (sub one (mul a (inv b))) zero → F)
    (a b : I → X) (member : I → Prop)
    (bound : ∀ i, member i → small (a i)) (growth : ∀ i, member i → large (b i))
    (i : I) (hi : member i) : nz (factor X I one sub mul inv a b i) := by
  have noZero := refute (a i) (b i) (bound i hi) (growth i hi)
  exact introduce (factor X I one sub mul inv a b i) noZero

/-- A predicate closed under multiplication and containing one propagates
from the selected factors to the product by the given induction rule. -/
theorem productNonzero {X : Type u} {I : Type w}
    (zero one : X) (sub mul : X → X → X) (inv : X → X)
    (rel : X → X → Prop) (nz small large : X → Prop) (F : Prop)
    (chain : ∀ x y z, rel x y → rel y z → rel x z)
    (right : ∀ x y z, rel x y → rel (mul x z) (mul y z))
    (left : ∀ x y z, rel x y → rel (mul z x) (mul z y))
    (assoc : ∀ x y z, rel (mul (mul x y) z) (mul x (mul y z)))
    (leftUnit : ∀ x, rel x (mul one x)) (rightUnit : ∀ x, rel (mul x one) x)
    (inverse : ∀ x, nz x → rel (mul (inv x) x) one)
    (difference : ∀ x y, rel (sub x y) zero → rel x y)
    (introduce : ∀ x, (rel x zero → F) → nz x)
    (move : ∀ x y, rel x y → small y → small x)
    (disjoint : ∀ x, small x → large x → F) (bottom : small zero)
    (a b : I → X) (member : I → Prop)
    (bound : ∀ i, member i → small (a i)) (growth : ∀ i, member i → large (b i))
    (product : (I → X) → X) (unitNZ : nz one)
    (closed : ∀ x y, nz x → nz y → nz (mul x y))
    (induct : ∀ (f : I → X) (P : X → Prop),
      (∀ x y, P x → P y → P (mul x y)) → P one →
      (∀ i, member i → P (f i)) → P (product f)) :
    nz (product (factor X I one sub mul inv a b)) := by
  have refute := impossible zero one sub mul inv rel nz small large F chain right left
    assoc leftUnit rightUnit inverse difference introduce move disjoint bottom
  have each := atIndex zero one sub mul inv rel nz small large F introduce refute
    a b member bound growth
  exact induct (factor X I one sub mul inv a b) nz closed unitNZ each

end Euler
