namespace Poincare.Transport
open Function
open scoped InnerProductSpace

-- The rank-one perturbation h I + w ⊗ f acts by h on ker(f).
-- Applying f after it multiplies f by h + f w.
theorem injective_rank_one {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (h : K) (w : E) (f : E →ₗ[K] K) (ht : h ≠ 0) (hr : h + f w ≠ 0) :
    Injective (fun v => h • v + f v • w) := by
  intro x y e
  exact Transported.rank_one E K (fun v => h • v + f v • w) (h • ·) (· + ·)
    (· • w) f ((h + f w) * ·) Eq Eq
    (fun _ _ _ _ ab cd ac => ab.symm.trans (ac.trans cd))
    (fun _ _ _ _ ab cd ac => ab.symm.trans (ac.trans cd))
    (fun _ _ => congrArg f) (fun _ _ => congrArg (· • w))
    (fun a b c d sum cd => add_right_cancel (cd ▸ sum : a + d = b + d))
    (fun _ => rfl)
    (fun a => by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
                          add_mul, mul_comm (f a) (f w)])
    (fun _ _ => mul_left_cancel₀ hr) (fun _ _ e => smul_right_injective (M := E) ht e)
    x y e

theorem injective_radial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) {h g : ℝ} (ht : h ≠ 0) (hr : h + ‖x‖ * g ≠ 0) :
    Injective (h • (1 : E →L[ℝ] E) + (g * (‖x‖)⁻¹) • ((innerSL ℝ x).smulRight x)) := by
  let f := (g * (‖x‖)⁻¹) • (innerSL ℝ x).toLinearMap
  have fe : ∀ v : E, f v = g * (‖x‖)⁻¹ * ⟪x, v⟫_ℝ := fun _ => rfl
  have fx : f x = ‖x‖ * g := by
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [fe, real_inner_self_eq_norm_sq]
    field_simp
  intro v w e
  apply injective_rank_one h x f ht (fx.symm ▸ hr : h + f x ≠ 0)
  simpa only [fe, mul_smul, add_apply, smul_apply,
    one_apply_eq_self, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply] using e

-- On the coordinate axis the two eigenvalues can vanish independently.
theorem zero_tangent :
    ¬ Injective (fun v : ℝ × ℝ => (0 : ℝ) • v + v.1 • ((1, 0) : ℝ × ℝ)) := by
  intro inj
  have e := inj (a₁ := (0, 1)) (a₂ := (0, 0)) (by simp)
  norm_num at e

theorem zero_radial :
    ¬ Injective (fun v : ℝ × ℝ => (1 : ℝ) • v + v.1 • ((-1, 0) : ℝ × ℝ)) := by
  intro inj
  have e := inj (a₁ := (1, 0)) (a₂ := (0, 0)) (by simp)
  norm_num at e

end Poincare.Transport
