import QuotientSize
import Lean.Util.CollectAxioms

namespace Quadratic.Level.Finite
open NumberField Ideal

variable (K : Type) [Field K] [NumberField K]

/-- A unit leaves no effective coordinates, even though the product runs over all places. -/
theorem unit_trivial : Subsingleton (Residues K 1) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := reduce_surjective K 1 x
  obtain ⟨y, rfl⟩ := reduce_surjective K 1 y
  rw [← sub_eq_zero, ← map_sub, reduce_zero_iff, reductions_iff]
  exact fun v hv => False.elim (v.isPrime.one_notMem hv)

/-- At zero the diagonal contains infinitely many distinct classes. -/
theorem zero_infinite : Infinite (Residues K 0) := by
  obtain ⟨p, hp⟩ := Ideal.exists_maximal (𝓞 K)
  let v : Place K := ⟨p, hp.isPrime, NeZero.ne p⟩
  apply Infinite.of_injective (fun a : 𝓞 K => reduce K 0 (integer K a))
  intro a b eq
  let f := algebraMap (𝓞 K) (v.adicCompletionIntegers K)
  have h : Ideal.Quotient.mk (localIdeal K 0 v) (f a) =
      Ideal.Quotient.mk (localIdeal K 0 v) (f b) := congrFun eq v
  have ideal : localIdeal K 0 v = ⊥ := span_singleton_eq_bot.mpr (map_zero f)
  rw [Ideal.Quotient.eq, ideal, Ideal.mem_bot, sub_eq_zero] at h
  exact FaithfulSMul.algebraMap_injective _ _ h

/-- A squared rational prime contributes both powers to the quotient size. -/
theorem level_four : Nat.card (Residues K 4) = 4 ^ Module.finrank ℤ (𝓞 K) := by
  rw [card_quotient K (by norm_num : (4 : 𝓞 K) ≠ 0)]
  simpa using (Ideal.absNorm_span_natCast (S := 𝓞 K) 4)

open Lean in
run_cmd do
  for name in [``approximate_mod, ``finite_local, ``finite_quotient, ``unit_trivial,
      ``zero_infinite, ``local_kernel, ``diagonal_surjective, ``diagonal_kernel, ``residueEquiv,
      ``card_quotient, ``level_four] do
    let axs ← collectAxioms name
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Checked absolute norm, level four, unit and zero controls"

end Quadratic.Level.Finite
