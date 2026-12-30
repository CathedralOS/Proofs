import SchurCoordinates

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

def liftInteger : O D →+* ℂ := (fixedLift D).toRingHom.comp (algebraMap (O D) (E D))

/-- The image of the free integral module in normalized coordinates.
    This uses a single complex embedding and asserts no discreteness there. -/
def integralVector : (BasisIndex D → O D) →+ Vec (Fintype.card (Index D)) where
  toFun v := normalized D (liftInteger D ∘ v)
  map_zero' := by simp
  map_add' v w := by
    rw [← map_add]
    exact congrArg (normalized D) (funext fun i => map_add (liftInteger D) (v i) (w i))

theorem integral_injective : Function.Injective (integralVector D) := by
  intro v w eq
  have e : liftInteger D ∘ v = liftInteger D ∘ w := (normalized D).injective eq
  exact funext fun i => RingOfIntegers.ext ((fixedLift D).injective (congrFun e i))

theorem integral_span :
    Submodule.span ℂ (Set.range (integralVector D)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  obtain ⟨x, rfl⟩ := (normalized D).surjective v
  have eq : x = ∑ i, x i • (liftInteger D ∘ Pi.single i (1 : O D)) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      simp [Pi.single_eq_of_ne ne.symm]
    · simp
  rw [eq, map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, rfl⟩)

variable (g : (standard D).rational)
include hl

theorem translate_integral {n : ℕ} (clear : Clears (n : O D) g.val.val)
    (v : BasisIndex D → O D) :
    integralVector D (clearedSchur D g clear *ᵥ v) =
      (n : ℂ) ^ totalDegree D • sourceAction D g (integralVector D v) := by
  have eq : (clearedSchur D g clear).map (liftInteger D) =
      (n : ℂ) ^ totalDegree D • sourceSchur D g := by
    ext s t
    exact clear_natural D hl g clear s t
  change normalized D (liftInteger D ∘ _) =
    _ • sourceAction D g (normalized D (liftInteger D ∘ v))
  have vec : liftInteger D ∘ (clearedSchur D g clear *ᵥ v) =
      (clearedSchur D g clear).map (liftInteger D) *ᵥ (liftInteger D ∘ v) :=
    funext (RingHom.map_mulVec _ _ _)
  rw [vec, eq, Matrix.smul_mulVec, map_smul, normalized_action]

theorem stable (clear : Clears (1 : O D) g.val.val) (v : Vec (Fintype.card (Index D))) :
    sourceAction D g v ∈ Set.range (integralVector D) ↔ v ∈ Set.range (integralVector D) := by
  have move (h : (standard D).rational) (c : Clears (1 : O D) h.val.val)
      (x : Vec (Fintype.card (Index D))) (mem : x ∈ Set.range (integralVector D)) :
      sourceAction D h x ∈ Set.range (integralVector D) := by
    obtain ⟨w, rfl⟩ := mem
    have h1 : Clears ((1 : ℕ) : O D) h.val.val := by simpa using c
    exact ⟨_, by simpa using translate_integral D hl h h1 w⟩
  refine ⟨fun h => ?_, move g clear v⟩
  have inv : Clears (1 : O D) (g⁻¹).val.val := by
    simpa using (Denominators.inverse D (r := 1) (X := g.val) (by simpa using clear))
  have e := move g⁻¹ inv _ h
  rwa [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at e

end Inequality.Ramification.Symmetric
end
