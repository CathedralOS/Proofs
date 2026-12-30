import InsertKernel
import FinitePrincipal
import LiftFraction

noncomputable section
namespace Quadratic.Level.Finite
open New NumberField IsDedekindDomain HeightOneSpectrum
attribute [local instance] residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (fields cutoff))

abbrev n : O D := level D

theorem n_ne_zero : (n D).val ≠ 0 :=
  Nat.cast_ne_zero.mpr (@Data.N_prime P (fields cutoff) D).ne_zero

/-- Scalar at every prime above N, with no support elsewhere. -/
def localScalar : fractions D →* (A D)ˣ :=
  (Units.map (insertAt (n D))).comp (fractions D).subtype

theorem scalar_integral (z : fractions D) : (localScalar D z).val ∈ integers (E D) := by
  obtain ⟨_, _, _, hb, e⟩ := presentation z
  exact integral_insert e hb

theorem scalar_away (z : fractions D) (v : HeightOneSpectrum (O D)) (h : n D ∉ v.asIdeal) :
    (localScalar D z).val v = 1 := away (n D) _ h

theorem scalar_at (z : fractions D) (v : HeightOneSpectrum (O D)) (h : n D ∈ v.asIdeal) :
    (localScalar D z).val v = embed D z.val.val v := atLevel (n D) _ h

theorem scalar_kernel (z : fractions D) :
    (localScalar D z).val - 1 ∈ scaled (E D) (n D).val ↔ Quadratic.Level.reduce D z = 1 := by
  obtain ⟨a, b, _, hb, e⟩ := presentation z
  rw [reduce_kernel D z a b e hb]
  exact insert_kernel (n_ne_zero D) e hb

theorem scalar_lift (u : normOne D) :
    ∃ z : fractions D, Quadratic.Level.reduce D z = u ∧
      (localScalar D z).val ∈ integers (E D) ∧ ((localScalar D z)⁻¹).val ∈ integers (E D) := by
  obtain ⟨z, h⟩ := Quadratic.Level.reduce_surjective D u
  refine ⟨z, h, scalar_integral D z, ?_⟩
  rw [← map_inv]
  exact scalar_integral D _

end Quadratic.Level.Finite
end
