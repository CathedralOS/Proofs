import Init.Prelude

namespace LocalProof

/-- Applying an additive map to the two sums removes both kernel terms.
The local argument needs neither symmetry nor the congruence rule for f. -/
theorem image (A : Type u) (plus : A → A → A) (e : A) (f : A → A) (R : A → A → Prop)
    (trans : ∀ x y z, R x y → R y z → R x z)
    (symm : ∀ x y, R x y → R y x)
    (congr : ∀ x y z, R y z → R (plus x y) (plus x z))
    (map : ∀ x y, R x y → R (f x) (f y))
    (distribute : ∀ x y, R (f (plus x y)) (plus (f x) (f y)))
    (unit : ∀ x, R (plus x e) x)
    (a b s t : A) (hs : R (f s) e) (ht : R (f t) e)
    (collision : R (plus a s) (plus b t)) : R (f a) (f b) :=
  let remove (x y : A) (killed : R (f y) e) : R (f (plus x y)) (f x) :=
    trans _ _ _ (distribute x y) (trans _ _ _ (congr _ _ _ killed) (unit _))
  trans _ _ _ (symm _ _ (remove a s hs)) (trans _ _ _ (map _ _ collision) (remove b t ht))

/-- Right multiplication preserves equality of Gram matrices. Reuse the
same noncommutative rearrangement on the two sides of the equality. -/
theorem frame (A : Type u) (times : A → A → A) (star : A → A) (R : A → A → Prop)
    (trans : ∀ x y z, R x y → R y z → R x z)
    (symm : ∀ x y, R x y → R y x)
    (left : ∀ x y z, R y z → R (times x y) (times x z))
    (right : ∀ x y z, R x y → R (times x z) (times y z))
    (assoc : ∀ x y z, R (times (times x y) z) (times x (times y z)))
    (flip : ∀ x y, R (star (times x y)) (times (star y) (star x)))
    (a b c : A) (same : R (times (star a) a) (times (star b) b)) :
    R (times (star (times a c)) (times a c)) (times (star (times b c)) (times b c)) :=
  let move (x z : A) :
      R (times (star (times x z)) (times x z)) (times (star z) (times (times (star x) x) z)) :=
    trans _ _ _ (right _ _ _ (flip x z))
      (trans _ _ _ (assoc _ _ _) (left _ _ _ (symm _ _ (assoc _ _ _))))
  trans _ _ _ (move a c) (trans _ _ _ (left _ _ _ (right _ _ _ same)) (symm _ _ (move b c)))

end LocalProof
