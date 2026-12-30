import TwistedMetric
import Lean.Util.CollectAxioms

noncomputable section
namespace Inequality.Adic.Metrics
open Matrix Finset
open scoped Matrix ComplexOrder

variable {s t k : ℕ}

open Module

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

namespace Tower.Auxiliary
variable {u : Tower t} (a : Auxiliary u)

theorem exists_basis : ∃ b : Basis (Fin t) ℂ (Vec t), ∀ i, b i ∈ a.vectors := by
  classical
  obtain ⟨s, hs, span, indep⟩ := exists_linearIndependent ℂ a.vectors
  have full : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : s → Vec t)) := by
    rw [Subtype.range_coe, span, a.span]
  let b : Basis s ℂ (Vec t) := Basis.mk indep full
  let _ : Fintype s := FiniteDimensional.fintypeBasisIndex b
  have card : Fintype.card s = t := by
    rw [← Module.finrank_eq_card_basis b]
    simp [Vec]
  refine ⟨b.reindex (Fintype.equivFinOfCardEq card), fun i => ?_⟩
  rw [Basis.reindex_apply]
  unfold b
  rw [Basis.mk_apply]
  exact hs ((Fintype.equivFinOfCardEq card).symm i).property

def basis : Basis (Fin t) ℂ (Vec t) := a.exists_basis.choose

open scoped Classical in
def common (δ : ℂ) : Finset (Vec t →ₗ[ℂ] ℂ) :=
  univ.image fun i => δ⁻¹ • a.basis.coord i

theorem detect_one (v : Place) {δ : ℂ} (nz : δ ≠ 0)
    (ξ : u.Twist) (allowed : (prime v).Coprime (u.level ξ))
    (small : value v δ ≤ value v (a.γ ξ)) (y : Vec t)
    (tests : ∀ φ ∈ a.common δ, value v (φ y) ≤ 1) : y ∈ u.family.atTwist v ξ := by
  classical
  let c := fun i => a.basis.repr y i / a.γ ξ
  have ok (i : Fin t) : embed v (c i) ∈ ball v := by
    have h := tests (δ⁻¹ • a.basis.coord i) (mem_image_of_mem _ (mem_univ i))
    change value v (δ⁻¹ * a.basis.repr y i) ≤ 1 at h
    have pos : 0 < value v δ := norm_pos_iff.mpr ((map_ne_zero_iff v.iso v.iso.injective).mpr nz)
    rw [map_mul, map_inv₀, inv_mul_le_iff₀ pos, mul_one] at h
    have positive : 0 < value v (a.γ ξ) :=
      norm_pos_iff.mpr ((map_ne_zero_iff v.iso v.iso.injective).mpr (a.nonzero ξ))
    unfold c
    rw [mem_ball, map_div₀, div_le_iff₀ positive, one_mul]
    exact h.trans small
  let z := fun i => a.γ ξ • a.basis i
  have expansion : y = ∑ i, c i • z i := by
    simp only [z, c, smul_smul, div_mul_cancel₀ _ (a.nonzero ξ)]
    exact (a.basis.sum_repr y).symm
  let L := (u.eval ξ).lift
  have eq : embed v ∘ (L *ᵥ y) = ∑ i, embed v (c i) • (embed v ∘ (L *ᵥ z i)) := by
    conv_lhs => rw [expansion, Matrix.mulVec_sum]
    ext j
    simp [Matrix.mulVec_smul, Finset.sum_apply]
  intro j
  change ((u.gauge ξ).act v *ᵥ (embed v ∘ (L *ᵥ y))) j ∈ ball v
  rw [eq, Matrix.mulVec_sum, Finset.sum_apply]
  apply (ball v).sum_mem
  intro i _
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact (ball v).mul_mem (ok i) (a.scaled v ξ allowed _ (a.exists_basis.choose_spec i) j)

/-- The same finite family works at every allowed place of a fixed twist. -/
theorem detectAt (v : Place) (ξ : u.Twist) (allowed : (prime v).Coprime (u.level ξ))
    (y : Vec t) (tests : ∀ φ ∈ a.common (a.γ ξ), value v (φ y) ≤ 1) :
    y ∈ u.family.atTwist v ξ :=
  a.detect_one v (a.nonzero ξ) ξ allowed le_rfl y tests

/-- Conversely, one scaled auxiliary basis works simultaneously for every
    admissible twist at a fixed place under a uniform lower bound. -/
theorem detect (v : Place) {δ : ℂ} (nz : δ ≠ 0)
    (small : ∀ ξ, (prime v).Coprime (u.level ξ) → value v δ ≤ value v (a.γ ξ))
    (ξ : u.Twist) (allowed : (prime v).Coprime (u.level ξ)) (y : Vec t)
    (tests : ∀ φ ∈ a.common δ, value v (φ y) ≤ 1) : y ∈ u.family.atTwist v ξ :=
  a.detect_one v nz ξ allowed (small ξ allowed) y tests

open Lean
run_cmd do
  for n in [``detect, ``detectAt] do
    let axioms ← collectAxioms n
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {n} in {axioms}"
  logInfo "Verified auxiliary basis tests for each twist and each place"

end Tower.Auxiliary

end Inequality.Adic.Metrics
end
