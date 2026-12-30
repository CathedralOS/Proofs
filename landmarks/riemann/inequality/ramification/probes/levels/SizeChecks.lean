import DiscreteRows
import Lean.Util.CollectAxioms

noncomputable section
namespace Inequality.Divisibility.Minors
open Matrix Adic Lean NumberField

variable {t : ℕ} {I : Type} (v : Adic.Place)

theorem over_integers (φ : I → Vec t →ₗ[ℂ] ℂ) {K : Type} [Field K] [NumberField K]
    (ι : 𝓞 K →+* ℂ) {d : ℂ} (ne : d ≠ 0)
    (h : ∀ i j, ∃ a, ι a = d * rows φ i j) : Levels v φ :=
  discrete_rows v φ ι (fun x => Colength.integral_bound v
    ((IsIntegral.of_finite ℤ x).map ι.toIntAlgHom)) ne h

private def growing (i : ℕ) : Vec 1 →ₗ[ℂ] ℂ :=
  ((prime v : ℂ)⁻¹ ^ i) • LinearMap.proj 0

/-- Each row has a denominator. Allowing those denominators to vary
    can destroy the maximum, even with one coordinate. -/
theorem no_maximum : ¬ Levels v (growing v) := by
  rintro ⟨level, decreasing, h⟩
  have large : 1 < (prime v : ℝ) := by exact_mod_cast v.below.property.one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (level 0) large
  have ne : (prime v : ℂ) ≠ 0 := by exact_mod_cast v.below.property.ne_zero
  let s : Fin 1 → ℕ := fun _ => k
  have eq : (select (rows (growing v)) s).det = (prime v : ℂ)⁻¹ ^ k := by
    simp [select, rows, growing, s]
  obtain ⟨m, hm⟩ := h s (by rw [eq]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero ne)))
  rw [eq, map_pow, map_inv₀, here, inv_inv] at hm
  exact hk.not_ge (hm.le.trans (decreasing (Nat.zero_le m)))

run_cmd do
  for name in #[``finite_above, ``discrete_sizes, ``discrete_rows, ``over_integers, ``no_maximum] do
    let axioms ← collectAxioms name
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axioms}"

end Inequality.Divisibility.Minors
end
