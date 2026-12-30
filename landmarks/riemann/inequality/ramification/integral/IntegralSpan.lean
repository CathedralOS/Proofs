import IntegralForms

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

section Representatives

variable {H : Type} [Group H] {L : Levels H} {d : ℕ}
  (ρ : Representation ℂ L.rational (Vec d))
  (X : L.Points → H)

/-- Evaluation at an arbitrary section of the double cosets, allowing
    simultaneous control of denominators. -/
def evaluateAt (point : ∀ c, L.point (X c) = c) : L.forms ρ ≃ₗ[ℂ] (L.Points → Vec d) where
  toFun f c := f.val (X c)
  invFun v := L.extend ρ (fun c => ρ (L.multiplier (X c))⁻¹ (v c))
  left_inv f := by
    apply (L.evaluate ρ).injective
    funext c
    change L.evaluate ρ ((L.evaluate ρ).symm
      (fun j => ρ (L.multiplier (X j))⁻¹ (f.val (X j)))) c = f.val c.out
    rw [LinearEquiv.apply_symm_apply]
    rw [L.recover ρ f (X c), point, ← mul_apply_eq_comp, ← map_mul,
      inv_mul_cancel, map_one, one_apply_eq_self]
  right_inv v := by
    funext c
    change ρ (L.multiplier (X c)) (ρ (L.multiplier (X (L.point (X c))))⁻¹
      (v (L.point (X c)))) = v c
    rw [point, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Representatives

theorem form_span :
    Submodule.span ℂ {f | IntegralForm D hl f} = ⊤ := by
  classical
  obtain ⟨r, hr, bounded⟩ := Grid.uniform D hl
  let R := representatives D hl bounded
  let L := standardLevel D hl
  let e := evaluateAt (L := L) (sourceAction D) R.rep R.projection
  let W := Submodule.span ℂ {f | IntegralForm D hl f}
  have all (f : SourceForms D hl) (h : ∀ c, e f c ∈ Set.range (integralVector D)) : f ∈ W := by
    have scaled : (r : ℂ) ^ totalDegree D • f ∈ W :=
      Submodule.subset_span (from_representatives D hl R f h)
    exact (W.smul_mem_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr hr.ne'))).mp scaled
  have each (c : L.Points) (v : Vec (Fintype.card (Index D))) :
      e.symm (Pi.single c v) ∈ W := by
    let delta := e.symm.toLinearMap.comp
      (LinearMap.single ℂ (fun _ : L.Points => Vec (Fintype.card (Index D))) c)
    have h : Submodule.span ℂ (Set.range (integralVector D)) ≤ W.comap delta := by
      rw [Submodule.span_le]
      intro x mem
      apply all (e.symm (Pi.single c x))
      intro j
      rw [LinearEquiv.apply_symm_apply]
      by_cases eq : j = c
      · simpa [eq] using mem
      · rw [Pi.single_eq_of_ne eq]
        exact ⟨0, map_zero _⟩
    rw [integral_span] at h
    exact h (show v ∈ (⊤ : Submodule ℂ _) from trivial)
  let _ : Finite L.Points := Grid.finite D hl
  let _ := Fintype.ofFinite L.Points
  rw [eq_top_iff]
  intro f _
  have eq : ∑ c, Pi.single c (e f c) = e f := by funext j; simp
  have mem : (∑ c, e.symm (Pi.single c (e f c))) ∈ W := W.sum_mem
    (fun c _ => each c _)
  rwa [← map_sum, eq, LinearEquiv.symm_apply_apply] at mem

end Inequality.Ramification.Symmetric
end
