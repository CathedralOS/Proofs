import HermitianDual
import FrameRadius

noncomputable section
namespace Inequality.Ramification.Pairing
open New NumberField Quadratic.Level Quadratic.Level.Finite Quadratic.Level.Adjoint
open Definite Denominators Matrix Minimum
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

/-- An integral trace pairing puts every Hermitian pairing in the inverse
different. The conductor clears these pairings simultaneously. -/
theorem trace_test (X : Ambient D) (z : Minimum.Vector D)
    (test : ∀ v, Inside D X v → ∃ n : ℤ,
      Algebra.trace ℚ (E D) (Star.star v ⬝ᵥ z) = (n : ℚ)) :
    Inside D X (FrameCost.conductor D • z) := by
  have clears : (FrameCost.conductor D : E D) ∈
      IsLocalization.coeSubmodule (E D) (differentIdeal ℤ (O D)) :=
    ⟨_, FrameCost.conductor_mem D, map_natCast (algebraMap (O D) (E D)) _⟩
  rw [coeSubmodule_differentIdeal ℤ ℚ, Submodule.mem_div_iff_forall_mul_mem] at clears
  apply (self_dual D X _).mp
  intro v hv
  have dual : Star.star v ⬝ᵥ z ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (O D) (E D)) := by
    apply Submodule.mem_traceDual.mpr
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_one.mp hx
    have scaled : Inside D X (Star.star a.val • v) := by
      have eq : embed D ∘ (Star.star a.val • v) =
          Star.star (embed D a.val) • (embed D ∘ v) := by
        funext i
        simp [star_embed]
      intro i
      rw [eq, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact (integers (E D)).mul_mem
        (star_integral (E D) ((diagonal_iff (E D) a.val).mpr ⟨a, rfl⟩)) (hv i)
    obtain ⟨n, hn⟩ := test _ scaled
    rw [star_smul, star_star, smul_dotProduct, smul_eq_mul] at hn
    refine ⟨n, ?_⟩
    rw [Algebra.traceForm_apply, mul_comm]
    simpa using hn.symm
  obtain ⟨a, ha⟩ := Submodule.mem_one.mp (clears _ dual)
  rw [dotProduct_smul, nsmul_eq_mul]
  exact ⟨a, ha.symm⟩

end Inequality.Ramification.Pairing
end
