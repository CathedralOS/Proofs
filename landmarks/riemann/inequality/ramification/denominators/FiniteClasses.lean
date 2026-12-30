import ClearEntries
import FiniteQuotient
import AdelicScaling

noncomputable section
namespace Inequality.Ramification.Denominators
open New NumberField Quadratic.Level Quadratic.Level.Finite
attribute [local instance] Quadratic.Level.residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} {D : @Data P (Quadratic.fields cutoff)}
    {H : Type} [Group H] (G : FiniteGroup D H) (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)
    (r : O D)

abbrev Classes := (G.principalData.levels hl).Points

structure Representatives where
  rep : Classes G hl → H
  projection : ∀ c, (G.principalData.levels hl).point (rep c) = c
  forward : ∀ c, Clears r (G.ambient (rep c))
  backward : ∀ c, Clears r (G.ambient (rep c)⁻¹)

namespace Representatives

variable {G hl r} (R : Representatives G hl r)

abbrev Entries (D : @Data P (Quadratic.fields cutoff)) (r s : O D) :=
  Fin (width D) → Fin (width D) → Quadratic.Level.Finite.Residues (E D) (modulus r s)

def record (s : O D) (c : Classes G hl) : Entries D r s :=
  residues r s _ (R.forward c)

theorem equivalent (hr : r ≠ 0) {s : O D} {c d : Classes G hl}
    (h : R.record s c = R.record s d) :
    (R.rep c)⁻¹ * R.rep d ∈ Congruence.subgroup s H G.ambient := by
  have one (b : Classes G hl) : G.ambient (R.rep b)⁻¹ * G.ambient (R.rep b) = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  change Congruence.Holds s (G.ambient _) ∧ Congruence.Holds s (G.ambient _)
  rw [map_mul, mul_inv_rev, inv_inv, map_mul]
  exact ⟨defect r s hr (R.forward c) (R.forward d) (R.backward c) (one c) h,
    defect r s hr (R.forward d) (R.forward c) (R.backward d) (one d) h.symm⟩

theorem weaken {s t : O D} (h : s ∣ t) :
    Congruence.subgroup t H G.ambient ≤ Congruence.subgroup s H G.ambient := by
  obtain ⟨u, rfl⟩ := h
  have sub : scaled (E D) (s * u).val ≤ scaled (E D) s.val := by
    intro x hx
    change ∃ a ∈ integers (E D), diagonal (E D) (s.val * u.val) * a = x at hx
    obtain ⟨a, ha, rfl⟩ := hx
    rw [map_mul, mul_assoc]
    exact ⟨_, (integers (E D)).mul_mem ((diagonal_iff _ _).mpr ⟨u, rfl⟩) ha, rfl⟩
  exact fun _ h => ⟨fun i j => sub (h.1 i j), fun i j => sub (h.2 i j)⟩

/-- A single matrix modulo r²π_M N suffices for both levels. -/
theorem separates (hr : r ≠ 0) : Function.Injective (R.record (scale D * n D)) := by
  intro c d eq
  have h := R.equivalent hr eq
  have level : (R.rep c)⁻¹ * R.rep d ∈ G.level :=
    ⟨weaken (dvd_mul_right _ _) h, weaken (dvd_mul_left _ _) h⟩
  let L := G.principalData.levels hl
  calc
    c = L.point (R.rep c) := (R.projection c).symm
    _ = L.point (R.rep c * ((R.rep c)⁻¹ * R.rep d)) :=
      (DoubleCoset.mk_mul_mem (H := L.rational) (K := L.level) ⟨_, level⟩ (R.rep c)).symm
    _ = L.point (R.rep d) := by rw [mul_inv_cancel_left]
    _ = d := R.projection d

theorem nonzero (hr : r ≠ 0) : modulus r (scale D * n D) ≠ 0 := by
  have hM : scale D ≠ 0 := fun h => principal_ne_zero D (by rw [← scale_val, h]; rfl)
  have hN : n D ≠ 0 := fun h => n_ne_zero D (by rw [h]; rfl)
  exact mul_ne_zero hr (mul_ne_zero (mul_ne_zero hM hN) hr)

theorem finiteEntries (hr : r ≠ 0) : Finite (Entries D r (scale D * n D)) := by
  have := finite_quotient (E D) (nonzero hr)
  unfold Entries
  infer_instance

include R in
theorem finite (hr : r ≠ 0) : Finite (Classes G hl) := by
  have := finiteEntries hr
  exact Finite.of_injective _ (R.separates hr)

end Representatives
end Inequality.Ramification.Denominators
end
