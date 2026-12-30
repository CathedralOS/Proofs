import Init.Prelude

namespace OmegaProofs

/-- Divisibility by a fixed element, using only closure under multiplication,
transport along equality and cancellation from an additive decomposition. -/
def RemainderLaw (N : Type u) : Prop :=
  ∀ (add mul : N → N → N) (eq : N → N → Prop) (D : N → Prop),
    (∀ x y, D x → D (mul x y)) →
    (∀ x y, eq x y → D x → D y) →
    (∀ x y, D x → D (add x y) → D y) →
    ∀ d b m a r, eq (mul d b) (add (mul m a) r) → D d → D m → D r

theorem commonDividesRemainder (N : Type u) : RemainderLaw N := by
  intro add mul eq D multiply transport cancel d b m a r equation left right
  have multiple : D (mul d b) := multiply d b left
  have sum : D (add (mul m a) r) := transport _ _ equation multiple
  exact cancel _ r (multiply m a right) sum

end OmegaProofs

#print axioms OmegaProofs.commonDividesRemainder
