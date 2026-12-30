import ShortFrames

noncomputable section
namespace Inequality.Ramification.Minimum
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Frames Matrix
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

abbrev Vector := Fin (width D) → E D

def Inside (X : Ambient D) (v : Vector D) : Prop :=
  ∀ i, ((X⁻¹).val *ᵥ (embed D ∘ v)) i ∈ integers (E D)

def energy (σ : E D →+* ℂ) (v : Vector D) : ℝ := ∑ i, ‖σ (v i)‖ ^ 2

theorem integral_norm {X : Ambient D} {v : Vector D} (h : Inside D X v) :
    ∃ a : 𝓞 (E D), Star.star v ⬝ᵥ v = a.val := by
  let w := embed D ∘ v
  let M := (X⁻¹).val
  have inv : Mᴴ * M = 1 := (X⁻¹).property.1
  have eq : Star.star (M *ᵥ w) ⬝ᵥ (M *ᵥ w) = embed D (Star.star v ⬝ᵥ v) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, inv, one_mulVec]
    simp only [w, dotProduct, map_sum, map_mul, Pi.star_apply, Function.comp_apply, star_embed]
  apply (diagonal_iff (E D) _).mp
  change embed D (Star.star v ⬝ᵥ v) ∈ integers (E D)
  rw [← eq]
  exact (integers (E D)).sum_mem fun i _ =>
    (integers (E D)).mul_mem (star_integral (E D) (h i)) (h i)

theorem norm_eq (v : Vector D) (σ : E D →+* ℂ) :
    ‖σ (Star.star v ⬝ᵥ v)‖ = energy D σ v := by
  have conj (a : E D) : σ (Star.star a) = starRingEnd ℂ (σ a) :=
    IsCMField.complexEmbedding_complexConj _ σ a
  have eq : σ (Star.star v ⬝ᵥ v) = (energy D σ v : ℂ) := by
    simp only [dotProduct, map_sum, map_mul, Pi.star_apply, conj, energy, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [eq, Complex.norm_real, Real.norm_of_nonneg]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem lower {X : Ambient D} {v : Vector D} (h : Inside D X v) (hv : v ≠ 0) :
    ∃ σ, 1 ≤ energy D σ v := by
  obtain ⟨a, ha⟩ := integral_norm D h
  have ne : a ≠ 0 := by
    intro zero
    obtain ⟨σ, _⟩ := NumberField.exists_conjugate_one_le_norm (one_ne_zero : (1 : 𝓞 (E D)) ≠ 0)
    have vanish : energy D σ v = 0 := by rw [← norm_eq, ha, zero]; simp
    apply hv
    ext i
    have hit := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg fun i => sq_nonneg ‖σ (v i)‖).mp vanish) i
    exact σ.injective (by simpa using hit)
  obtain ⟨σ, hs⟩ := NumberField.exists_conjugate_one_le_norm ne
  exact ⟨σ, by rw [← norm_eq, ha]; exact hs⟩

end Inequality.Ramification.Minimum
end
