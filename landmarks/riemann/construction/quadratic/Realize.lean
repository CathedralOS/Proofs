import Stabilizers
import Discriminant
import Split
import Tower

open NumberField Ideal New
open scoped nonZeroDivisors
noncomputable section
namespace Quadratic

local instance residueClass (P : Parameters) : Fact (P.d % 4 = 3) := by
  have : 8 ∣ 2 * (P.d + 1) :=
    ((by decide : 8 ∣ 18480).trans P.dvd_q₀).trans P.q₀_dvd_and_not_dvd.1
  exact ⟨by omega⟩

abbrev Integers (P : Parameters) := 𝓞 (QuadField P.d)

lemma principal (P : Parameters) (I : (Ideal (Integers P))⁰) (trivial : ClassGroup.mk0 I = 1) :
    ∃ x : Integers P, x * star x = (absNorm I.val : ℕ) := by
  obtain ⟨x, hx⟩ := (ClassGroup.mk0_eq_one_iff I.property).mp trivial
  exact ⟨x, by rw [hx]; exact (QuadField.absNorm_span_eq_mul_star _ x).symm⟩

lemma level_split (P : Parameters) (s p : ℕ) (hp : p.Prime) (one : p ≡ 1 [MOD P.q₂ s ^ 2]) :
    ∃ I J : (Ideal (Integers P))⁰, absNorm I.val = p ∧ absNorm J.val = p ∧
      ClassGroup.mk0 (I * J) = 1 := by
  have modulus : P.q₀ * P.d ∣ P.q₂ s ^ 2 :=
    (dvd_pow_self _ (by omega : s + 6 ≠ 0)).trans (dvd_pow_self _ two_ne_zero)
  have four : 4 ∣ P.q₀ * P.d := ((by decide : 4 ∣ 18480).trans P.dvd_q₀).mul_right _
  obtain ⟨I, J, hi, hj, hprod⟩ := QuadField.split P.d hp
    (one.of_dvd (four.trans modulus)) (one.of_dvd ((dvd_mul_left ..).trans modulus))
  have nz (A : Ideal (Integers P)) (h : absNorm A = p) : A ∈ (Ideal (Integers P))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro hz
    exact hp.ne_zero (h.symm.trans (by rw [hz, map_zero]))
  refine ⟨⟨I, nz I hi⟩, ⟨J, nz J hj⟩, hi, hj, ?_⟩
  exact (ClassGroup.mk0_eq_one_iff (Submonoid.mul_mem _ (nz I hi) (nz J hj))).mpr ⟨p, hprod⟩

def idealNorm (P : Parameters) : (Ideal (Integers P))⁰ →* ℕ where
  toFun I := absNorm I.val
  map_one' := map_one _
  map_mul' _ _ := map_mul _ _ _

/-- The scale construction works for any fixed lower cutoff. -/
@[instance_reducible] def fields (cutoff : Parameters → ℝ) : Construction.Fields where
  context := ⟨cutoff, fun P => classNumber (QuadField P.d), fun _ => classNumber_pos _⟩
  base := Integers
  extension P s := 𝓞 (Tower P.d (P.q₁ s))
  discr P s := rootDiscr (Tower P.d (P.q₁ s))
  range P s := Quadratic.range P.d (P.q₁ s)
  imaginary P s := Quadratic.imaginary P.d (P.q₁ s)
    (((by decide : 4 ∣ 18480).trans P.dvd_q₀).mul_right _)
  ideals P := (Ideal (Integers P))⁰
  labels P := ClassGroup (Integers P)
  index P := Fintype.equivFin _
  label P := ClassGroup.mk0 (R := Integers P)
  norm := idealNorm
  principal := Quadratic.principal
  split := level_split

end Quadratic

theorem Criterion.fromQuadratic
    (inputs : ∃ cutoff, @Projection.LocalEstimates (Quadratic.fields cutoff)) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, bounds⟩ := inputs
  exact @Criterion.fromStabilizers (Quadratic.fields cutoff) bounds

#print axioms Quadratic.fields
#print axioms Criterion.fromQuadratic
end
