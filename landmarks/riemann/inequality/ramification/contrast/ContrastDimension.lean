import RestrictedBasis

noncomputable section
namespace Inequality.Ramification.Contrast
open Module Finset
open scoped Classical
open New Residues
variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
    (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {X S : Type} [Fintype X] [MulAction (UnitsAt K) X]
    [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S] (a : Scalars (UnitsAt K) X S)
variable (card : ∀ i, Nat.card (K i) = D.N)

include card in
theorem units_card : Fintype.card (UnitsAt K) = (D.N - 1) ^ D.f := by
  have size (i : Fin D.f) : Fintype.card (K i)ˣ = D.N - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, card]
  unfold UnitsAt
  rw [Fintype.card_pi]
  simp_rw [size]
  simp

include card in
omit [FiniteDimensional ℂ S] in
theorem selected_card :
    Fintype.card (Index K a) = (D.N - 2) ^ D.f * Fintype.card (Fiber a) := by
  have size (i : Fin D.f) : Fintype.card (Away (K i)ˣ) = D.N - 2 := by
    rw [Fintype.card_subtype_compl (fun x : (K i)ˣ => x = 1)]
    simp [← Nat.card_eq_fintype_card, Nat.card_units, card, Nat.sub_sub]
  unfold Index Selected Interior
  rw [Fintype.card_prod, Fintype.card_pi]
  simp_rw [size]
  simp

include card in
theorem dimension :
    finrank ℂ (space K a.translate) = (D.N - 2) ^ D.f * Fintype.card (Fiber a) := by
  rw [(restricted K a).finrank_eq, Module.finrank_pi, selected_card K a card]

include card in
theorem fraction :
    (D.N - 1) ^ D.f * finrank ℂ (space K a.translate) =
      (D.N - 2) ^ D.f * finrank ℂ S := by
  rw [dimension K a card, (full a).finrank_eq, Module.finrank_pi, @Fintype.card_prod (UnitsAt K) (Fiber a),
    units_card K card, mul_left_comm]

end Inequality.Ramification.Contrast
end
