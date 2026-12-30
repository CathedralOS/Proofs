import ImageBound
import AdjointStar
import UniformDenominator

noncomputable section
namespace Inequality.Ramification.Images
open New NumberField Quadratic.Level Quadratic.Level.Finite Quadratic.Level.Adjoint
open Definite Denominators Matrix
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

abbrev Entries := Matrix (Fin (width D)) (Fin (width D)) (integers (E D))

variable {X : Ambient D} {r : ℕ}

def lift (h : Clears (r : O D) X.val) : Entries D :=
  Matrix.of fun i j => ⟨_, h i j⟩

theorem lift_val (h : Clears (r : O D) X.val) :
    (lift D h).map (integers (E D)).subtype = (r : A D) • X.val := by
  apply Matrix.ext
  intro i j
  change embed D (r : E D) * X.val i j = (r : A D) * X.val i j
  rw [map_natCast]

theorem lift_mul (h : Clears (r : O D) X.val) :
    lift D h * lift D (inverse D h) = ((r ^ 2 : ℕ) : integers (E D)) • (1 : Entries D) := by
  apply Matrix.map_injective (integers (E D)).subtype_injective
  dsimp only
  rw [Matrix.map_mul, lift_val, lift_val, Matrix.smul_mul, Matrix.mul_smul,
    show X.val * (X⁻¹).val = 1 from X.property.2, smul_smul]
  apply Matrix.ext
  intro i j
  by_cases eq : i = j <;> simp [sq, eq]

def reduced (h : Clears (r : O D) X.val) :=
  (lift D h).map (reduce (E D) ((r ^ 2 : ℕ) : O D))

theorem reduced_mul (h : Clears (r : O D) X.val) :
    reduced D h * reduced D (inverse D h) = 0 := by
  have vanishes : reduce (E D) ((r ^ 2 : ℕ) : O D) ((r ^ 2 : ℕ) : integers (E D)) = 0 := by
    apply (reduce_zero_iff _ _ _).mpr
    refine ⟨1, (integers (E D)).one_mem, ?_⟩
    change embed D ((r ^ 2 : ℕ) : E D) * 1 = ((r ^ 2 : ℕ) : A D)
    rw [map_natCast, mul_one]
  unfold reduced
  rw [← Matrix.map_mul, lift_mul]
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, vanishes,
    zero_mul, Matrix.zero_apply]

theorem reduced_adjoint (h : Clears (r : O D) X.val) :
    (reduced D h).transpose.map (starResidues (E D) (r ^ 2)) =
      reduced D (inverse D h) := by
  apply Matrix.ext
  intro i j
  change starResidues (E D) (r ^ 2) (reduce (E D) _ (lift D h j i)) =
    reduce (E D) _ (lift D (inverse D h) i j)
  rw [starResidues_reduce]
  apply congrArg
  apply Subtype.ext
  change Star.star (embed D (r : E D) * X.val j i) = embed D (r : E D) * Star.star (X.val j i)
  rw [map_natCast, star_mul, star_natCast, mul_comm]

theorem small_image (hr : r ≠ 0) (h : Clears (r : O D) X.val) :
    Nat.card (Set.range (reduced D h).mulVec) ≤
      r ^ (Module.finrank ℤ (O D) * width D) := by
  have ne : ((r ^ 2 : ℕ) : O D) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hr)
  have := finite_quotient (E D) ne
  have same := card_conjugate_transpose (E D) ne (starResidues (E D) (r ^ 2)) (reduced D h)
  rw [reduced_adjoint] at same
  have bound := square_le (reduced_mul D h) same
  rw [Fintype.card_fin, card_quotient _ ne, Ideal.absNorm_span_natCast,
    ← pow_mul, ← pow_mul] at bound
  apply le_of_pow_le_pow_left₀ (show 2 ≠ 0 by decide) (Nat.zero_le _)
  rw [← pow_mul, mul_comm _ 2]
  exact bound

end Inequality.Ramification.Images
end
