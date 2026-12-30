import FinitePrincipal
import FiniteReduction
import Mathlib.NumberTheory.NumberField.House
import Lean.Util.CollectAxioms

namespace Quadratic.Level.Finite
open New NumberField IsDedekindDomain HeightOneSpectrum
attribute [local instance] residueClass
variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (fields cutoff))

theorem support_finite : {v : Place (E D) | scale D ∈ v.asIdeal}.Finite :=
  finite_support (E D) (show scale D ≠ 0 from fun h =>
    principal_ne_zero D (by rw [← scale_val, h]; rfl))

theorem over_auxiliary (v : Place (E D)) (h : scale D ∈ v.asIdeal) :
    ∃ i, (auxiliary D i : 𝓞 (E D)) ∈ v.asIdeal := by
  let a : Integers P := @Data.piMBar P (fields cutoff) D
  let φ := RingOfIntegers.mapRingHom (algebraMap (QuadField P.d) (E D))
  have eq : φ a * φ (star a) = (auxiliary D 0 : 𝓞 (E D)) * auxiliary D 1 := by
    rw [← map_mul, show a * star a = (auxiliary D 0 : Integers P) * auxiliary D 1 from
      @Data.piMBar_mul_star P (fields cutoff) D, map_mul, map_natCast, map_natCast]
  have mem : (auxiliary D 0 : 𝓞 (E D)) * auxiliary D 1 ∈ v.asIdeal :=
    eq ▸ v.asIdeal.mul_mem_left (φ a) h
  exact (v.isPrime.mem_or_mem mem).elim (fun t => ⟨0, t⟩) (fun t => ⟨1, t⟩)

theorem check_places (x : integers (E D)) :
    x.val ∈ J D ↔ ∀ v : Place (E D), (∃ i, (auxiliary D i : 𝓞 (E D)) ∈ v.asIdeal) →
      reduce (E D) (scale D) x v = 0 := by
  change x.val ∈ scaled (E D) (scale D).val ↔ _
  constructor
  · intro h v _
    exact congrFun ((reduce_zero_iff _ _ _).mpr h) v
  · intro h
    exact (reductions_iff _ _ _).mpr (fun v hv => h v (over_auxiliary D v hv))

-- An arbitrary adele must first be integral everywhere. Then only the
-- finite support of the level generator can impose further conditions.
theorem mem_J_iff (x : A D) :
    x ∈ J D ↔ ∃ hx : x ∈ integers (E D),
      ∀ v : Place (E D), scale D ∈ v.asIdeal → reduce (E D) (scale D) ⟨x, hx⟩ v = 0 := by
  constructor
  · intro h
    have hx : x ∈ integers (E D) := by
      obtain ⟨y, hy, rfl⟩ := h
      exact (integers (E D)).mul_mem (integer (E D) (scale D)).property hy
    exact ⟨hx, (reductions_iff (E D) (scale D) ⟨x, hx⟩).mp h⟩
  · rintro ⟨hx, zero⟩
    exact (reductions_iff (E D) (scale D) ⟨x, hx⟩).mpr zero

theorem valuation_iff (x : A D) :
    x ∈ J D ↔ ∀ v : Place (E D), Valued.v (x v) ≤ v.valuation (E D) (principal D) := by
  rw [J, scaled_iff (E D) (principal_ne_zero D)]
  change (∀ v : Place (E D), diagonal (E D) (principal D)⁻¹ v * x v ∈
    v.adicCompletionIntegers (E D)) ↔ _
  apply forall_congr'
  intro v
  rw [mem_adicCompletionIntegers, map_mul]
  have hv : Valued.v (diagonal (E D) (principal D)⁻¹ v) =
      (v.valuation (E D) (principal D))⁻¹ := by
    rw [← map_inv₀]
    exact valuedAdicCompletion_eq_valuation' v _
  rw [hv, inv_mul_le_iff₀ ((v.valuation (E D)).pos_iff.mpr (principal_ne_zero D)), mul_one]

-- Even the identity element of the integral subring fails the principal
-- congruence. Replacing the lattice by the whole subring loses divisibility.
theorem one_not_mem : (1 : A D) ∉ J D := by
  intro h
  obtain ⟨q, eq⟩ := integral D 1 (by rwa [map_one])
  have ne : q ≠ 0 := by
    rintro rfl
    exact one_ne_zero (eq.trans (mul_zero _))
  obtain ⟨σ, lower⟩ := NumberField.exists_conjugate_one_le_norm ne
  have big : 1 < ‖σ (principal D)‖ := by
    have low (i : Fin 2) : (2 : ℝ) ≤ auxiliary D i := by
      exact_mod_cast (@Data.levelPrime_prime P (fields cutoff) D i).two_le
    have prod := mul_le_mul (low 0) (low 1) (by norm_num) (by positivity)
    nlinarith [norm_principal D σ, norm_nonneg (σ (principal D))]
  have norm := congrArg (fun x => ‖σ x‖) eq
  simp only [map_one, norm_one, map_mul, norm_mul] at norm
  exact big.not_ge ((le_mul_of_one_le_right (norm_nonneg _) lower).trans_eq norm.symm)

open Lean in
run_cmd do
  for name in [``integral_iff, ``integral, ``quotient, ``support_finite, ``check_places,
      ``mem_J_iff, ``valuation_iff, ``one_not_mem] do
    let axioms ← collectAxioms name
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axioms}"
  logInfo "Verified principal divisibility, finite-place tests and the missing-scale control"

end Quadratic.Level.Finite
