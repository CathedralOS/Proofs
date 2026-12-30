import Init.Prelude

namespace Euler

theorem separate {X : Type u} (rel : X → X → Prop) (small large : X → Prop) (F : Prop)
    (move : ∀ x y, rel x y → small y → small x)
    (disjoint : ∀ x, small x → large x → F)
    (b a : X) (grows : large b) (bounded : small a) (equal : rel b a) : F :=
  disjoint b (move b a equal bounded) grows

/-- A vanishing Euler factor would force the denominator b into the unit ball. -/
theorem impossible {X : Type u} (zero one : X) (sub mul : X → X → X) (inv : X → X)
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
    (a b : X) (bounded : small a) (grows : large b)
    (vanish : rel (sub one (mul a (inv b))) zero) : F := by
  have nonzero := introduce b (separate rel small large F move disjoint b zero grows bottom)
  have unit := difference _ _ vanish
  have scaled := chain _ _ _ (leftUnit b) (right _ _ b unit)
  have grouped := chain _ _ _ scaled (assoc a (inv b) b)
  have reduced := chain _ _ _ grouped (left _ _ a (inverse b nonzero))
  have equal := chain _ _ _ reduced (rightUnit a)
  exact separate rel small large F move disjoint b a grows bounded equal

end Euler
