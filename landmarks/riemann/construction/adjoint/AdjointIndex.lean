import QuotientSize
import MatrixPairing
import LocalCharacters

noncomputable section
namespace Quadratic.Level.Adjoint
open Quadratic.Level.Finite NumberField IsDedekindDomain HeightOneSpectrum Matrix

variable (K : Type) [Field K] [NumberField K] {t : 𝓞 K}

/-- Divisibility descends from the local valuation ring to each local quotient.
This argument keeps nilpotents, including those at ramified primes. -/
theorem local_chain (t : 𝓞 K) (v : Place K)
    (a b : (v.adicCompletionIntegers K) ⧸ localIdeal K t v) : a ∣ b ∨ b ∣ a := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  have order : x ∣ y ∨ y ∣ x := by
    rw [(adicCompletionIntegers.integers K v).dvd_iff_le,
      (adicCompletionIntegers.integers K v).dvd_iff_le]
    exact le_total _ _
  exact order.imp (map_dvd _) (map_dvd _)

theorem primitive_residues (ht : t ≠ 0) :
    ∃ ψ : AddChar (Residues K t) ℂ, ψ.IsPrimitive := by
  classical
  let R (v : Place K) := (v.adicCompletionIntegers K) ⧸ localIdeal K t v
  apply primitive_product R (finite_support K ht).toFinset
  · intro x v hv
    rw [Set.Finite.mem_toFinset]
    by_contra away
    apply hv
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x v)
    rw [← ha, Ideal.Quotient.eq_zero_iff_mem, localIdeal, Ideal.mem_span_singleton]
    exact (unit_away K t v away).dvd
  · intro v
    have : Finite (R v) := finite_local K ht v
    exact primitive_of_chain (R v) (local_chain K t v)

variable {m n : Type} [Fintype m] [Fintype n]

theorem card_transpose (ht : t ≠ 0) (A : Matrix m n (Residues K t)) :
    Nat.card (Set.range A.mulVec) = Nat.card (Set.range A.transpose.mulVec) := by
  have : Finite (Residues K t) := finite_quotient K ht
  obtain ⟨_, h⟩ := primitive_residues K ht
  exact card_of_primitive h A

theorem card_transpose_quotient (ht : t ≠ 0) (A : Matrix m n (𝓞 K ⧸ Ideal.span {t})) :
    Nat.card (Set.range A.mulVec) = Nat.card (Set.range A.transpose.mulVec) := by
  have : Finite (𝓞 K ⧸ Ideal.span {t}) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.span_singleton_eq_bot.ne.mpr ht)
  obtain ⟨_, h⟩ := primitive_residues K ht
  exact card_of_primitive (primitive_equiv (residueEquiv K ht) h) A

end Quadratic.Level.Adjoint
