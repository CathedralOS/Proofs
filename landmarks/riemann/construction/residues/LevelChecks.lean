import ActualResidues
import Lean.Util.CollectAxioms

namespace Quadratic.Level
open New NumberField Ideal UniqueFactorizationMonoid
attribute [local instance] residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (fields cutoff))

-- Exactly one conjugate vanishes at every prime over N.
theorem conjugate_iff (I : Ideal (𝓞 (E D))) (hI : I.IsPrime) (hN : (level D : 𝓞 (E D)) ∈ I) :
    star (generator D) ∈ I ↔ generator D ∉ I := by
  have hp : (level D).Prime := @Data.N_prime P (fields cutoff) D
  have hx : generator D * star (generator D) ≠ 0 := by
    rw [product]; exact Nat.cast_ne_zero.mpr hp.ne_zero
  have left : span {generator D} ≠ ⊥ := span_singleton_eq_bot.ne.mpr (left_ne_zero_of_mul hx)
  have right : span {star (generator D)} ≠ ⊥ :=
    span_singleton_eq_bot.ne.mpr (right_ne_zero_of_mul hx)
  have nodup := squarefree hp (mul_one (level D : 𝓞 (E D)))
    (fun J h m => (aboveLevel D J h m).1)
  rw [← product, ← span_singleton_mul_span_singleton, normalizedFactors_mul left right] at nodup
  constructor
  · intro hy hx'
    exact Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add nodup)
      ((Ideal.mem_normalizedFactors_iff left).mpr ⟨hI, by simpa using hx'⟩)
      ((Ideal.mem_normalizedFactors_iff right).mpr ⟨hI, by simpa using hy⟩)
  · rw [← product] at hN
    exact (hI.mem_or_mem hN).resolve_left

-- Swapping π and its conjugate would therefore select different ideals.
theorem conjugate_ne_zero (i : Fin (size D)) :
    Ideal.Quotient.mk (primeAt D i) (star (generator D)) ≠ 0 := by
  have h := member D i
  have hp : (level D : 𝓞 (E D)) ∈ primeAt D i := by
    rw [← product]
    exact (primeAt D i).mul_mem_right _ h.2
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, conjugate_iff D _ h.1 hp]
  exact not_not.mpr h.2

-- Independently restate the count and each field size in terms of the
-- original record, with the exact parameters expected by Residues.
open Inequality.Ramification.Residues in
example (cutoff : Parameters → ℝ) :
    let _ : Construction.Fields := fields cutoff
    ∀ (P : Parameters) (D : Data P),
      (support D.piN).card = D.f ∧
      (∀ i : Fin D.f, Nat.card (residue D i) = D.N) ∧
      (generators (residue D) (card D)).length = D.f ∧
      ∀ g ∈ generators (residue D) (card D), orderOf g = D.N - 1 := by
  intro _ P D
  exact ⟨Level.count D _ D.piN_mul_star, card D,
    Inequality.Ramification.Residues.count _ _, orders _ _⟩

open Lean in
run_cmd do
  for name in [``degree, ``split, ``squarefree, ``count, ``card,
      ``conjugate_iff, ``conjugate_ne_zero] do
    let used ← collectAxioms name
    unless used.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {used}"
  logInfo "Checked degree, residue fields, prime support and conjugate exclusion"

end Quadratic.Level
