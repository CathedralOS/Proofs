import ArchPairing

noncomputable section
namespace Inequality.Ramification.Pairing
open New NumberField Quadratic.Level Quadratic.Level.Finite Quadratic.Level.Adjoint
open Definite Denominators Matrix Minimum
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

open Module Submodule
open scoped Classical InnerProductSpace

abbrev Space := span ℝ (Set.range (arch D))

def place : Minimum.Vector D →ₗ[ℚ] Space D where
  toFun v := ⟨arch D v, subset_span (Set.mem_range_self v)⟩
  map_add' x y := Subtype.ext (map_add (arch D) x y)
  map_smul' q v := Subtype.ext (map_smul (arch D) q v)

theorem place_val (v : Minimum.Vector D) : (place D v).val = arch D v := rfl

def lattice (X : Ambient D) : Submodule ℤ (Space D) where
  carrier := {u | ∃ v, Inside D X v ∧ place D v = u}
  zero_mem' := ⟨0, by intro i; simp, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    refine ⟨v + w, ?_, map_add _ _ _⟩
    intro i
    rw [show embed D ∘ (v + w) = embed D ∘ v + embed D ∘ w by ext; simp,
      mulVec_add, Pi.add_apply]
    exact (integers (E D)).add_mem (hv i) (hw i)
  smul_mem' := by
    rintro n _ ⟨v, hv, rfl⟩
    refine ⟨n • v, ?_, map_zsmul _ _ _⟩
    intro i
    rw [show embed D ∘ (n • v) = n • (embed D ∘ v) by ext; simp,
      mulVec_smul, Pi.smul_apply]
    exact (integers (E D)).zsmul_mem (hv i) n

theorem mem_lattice (X : Ambient D) (u : Space D) :
    u ∈ lattice D X ↔ ∃ v, Inside D X v ∧ place D v = u := Iff.rfl

theorem clear (X : Ambient D) (v : Minimum.Vector D) :
    ∃ n : ℕ, 0 < n ∧ Inside D X (n • v) := by
  obtain ⟨n, pos, h⟩ := clear_family (E D) ((X⁻¹).val *ᵥ (embed D ∘ v))
  refine ⟨n, pos, fun i => ?_⟩
  rw [show embed D ∘ (n • v) = n • (embed D ∘ v) by ext; simp,
    mulVec_smul, Pi.smul_apply, nsmul_eq_mul]
  simpa using h i

end Inequality.Ramification.Pairing
end
