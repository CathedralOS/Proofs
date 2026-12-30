import ReceiveCancel
import QuotientSize

namespace Inequality.Ramification.Images
open Matrix

/-- One lift of each value of f plus a value of g determines both
    entries, provided f vanishes on the image of g. -/
theorem product_le {A : Type} [AddGroup A] [Finite A] (f g : A → A)
    (add : ∀ x y, f (x + y) = f x + f y) (zero : ∀ x, f (g x) = 0) :
    Nat.card (Set.range f) * Nat.card (Set.range g) ≤ Nat.card A := by
  let lift (x : Set.range f) := x.property.choose
  let encode (p : Set.range f × Set.range g) := lift p.1 + p.2.val
  have killed (y : Set.range g) : f y.val = 0 := by
    obtain ⟨_, a, rfl⟩ := y
    exact zero a
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective encode
  rintro ⟨x, y⟩ ⟨z, w⟩ eq
  have observed := Transported.recover_image A (· + ·) 0 f Eq
    (fun _ _ _ => Eq.trans) (fun _ _ => Eq.symm)
    (fun a _ _ => congrArg (a + ·)) (fun _ _ => congrArg f) add add_zero
    (lift x) (lift z) y.val w.val (killed y) (killed w) eq
  have same : x = z := Subtype.ext (x.property.choose_spec.symm.trans
    (observed.trans z.property.choose_spec))
  subst z
  exact Prod.ext rfl (Subtype.ext (add_left_cancel (show lift x + y.val = lift x + w.val from eq)))

theorem square_le {R ι : Type} [CommRing R] [Finite R] [Fintype ι]
    {F G : Matrix ι ι R} (zero : F * G = 0)
    (same : Nat.card (Set.range F.mulVec) = Nat.card (Set.range G.mulVec)) :
    Nat.card (Set.range F.mulVec) ^ 2 ≤ Nat.card R ^ Fintype.card ι := by
  have killed (x : ι → R) : F *ᵥ G *ᵥ x = 0 := by rw [mulVec_mulVec, zero, zero_mulVec]
  have h := product_le F.mulVec G.mulVec F.mulVec_add killed
  rwa [← same, ← sq, Nat.card_fun, Nat.card_eq_fintype_card (α := ι)] at h

end Inequality.Ramification.Images
