import LevelCount

noncomputable section
namespace Quadratic.Level
open New NumberField Ideal
attribute [local instance] residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (fields cutoff))

abbrev size : ℕ := @Data.f (fields cutoff) P D
abbrev level : ℕ := @Data.N P (fields cutoff) D
abbrev generator : 𝓞 (E D) := @Data.piN P (fields cutoff) D

theorem product : generator D * star (generator D) = level D :=
  @Data.piN_mul_star P (fields cutoff) D

theorem nonzero : generator D ≠ 0 := by
  have prime : (level D).Prime := @Data.N_prime P (fields cutoff) D
  exact left_ne_zero_of_mul (show generator D * star (generator D) ≠ 0 by
    rw [product]; exact Nat.cast_ne_zero.mpr prime.ne_zero)

def places : Fin (size D) ≃ ↥(support (generator D)) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact count D _ (product D))).symm

def primeAt (i : Fin (size D)) : Ideal (𝓞 (E D)) := (places D i).val

theorem member (i : Fin (size D)) :
    (primeAt D i).IsPrime ∧ generator D ∈ primeAt D i :=
  (support_iff (nonzero D) _).mp (places D i).property

instance maximal (i : Fin (size D)) : (primeAt D i).IsMaximal :=
  (member D i).1.isMaximal (by
    intro e
    have mem := (member D i).2
    rw [e, Ideal.mem_bot] at mem
    exact nonzero D mem)

def residue (i : Fin (size D)) := (𝓞 (E D)) ⧸ primeAt D i

instance field (i : Fin (size D)) : Field (residue D i) :=
  Ideal.Quotient.field (primeAt D i)

theorem card (i : Fin (size D)) : Nat.card (residue D i) = level D := by
  have h := member D i
  have levelMem : (level D : 𝓞 (E D)) ∈ primeAt D i := by
    rw [← product]
    exact (primeAt D i).mul_mem_right _ h.2
  have n := (aboveLevel D _ h.1 levelMem).2
  rw [Ideal.absNorm_apply] at n
  exact n

instance finite (i : Fin (size D)) : Fintype (residue D i) := by
  have prime : (level D).Prime := @Data.N_prime P (fields cutoff) D
  have positive : 0 < Nat.card (residue D i) := by rw [card]; exact prime.pos
  have : Finite (residue D i) := Nat.finite_of_card_ne_zero positive.ne'
  exact Fintype.ofFinite _

end Quadratic.Level
end
