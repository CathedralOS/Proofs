import FractionMap

noncomputable section
namespace Quadratic.Level
open New NumberField Ideal Inequality.Ramification.Residues
attribute [local instance] residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (fields cutoff))

-- Solve u · conjugate(y) = y by prescribing coordinates (a,1),
-- where u has coordinates (a,a⁻¹).
theorem split_lift (u : normOne D) :
    ∃ y : (ModN D)ˣ, u.val.val * conjugate D y.val = y.val := by
  let a := (twoSides D u.val).1
  obtain ⟨y, hy⟩ := (twoSides D).surjective (a, 1)
  have h := (Split.member _ _ (swap_units D) u.val).mp u.property
  have eq : u.val * Units.map (conjugate D).toMonoidHom y = y := by
    apply (twoSides D).injective
    rw [map_mul, swap_units, hy]
    exact Prod.ext (mul_one _) ((mul_comm _ _).trans h)
  exact ⟨y, congrArg Units.val eq⟩

theorem numerator_ne_zero (x : O D) (hx : IsUnit (modLevel D x)) : x.val ≠ 0 := by
  have positive : 0 < size D := Fintype.card_pos
  let i : Fin (size D) := ⟨0, positive⟩
  have hx' : IsUnit (Ideal.Quotient.mk (primeAt D i) x) := by
    exact hx.map ((Pi.evalRingHom (residue D) i).comp
      ((RingHom.fst _ _).comp (decompose D).toRingHom))
  intro h
  have zero : x = 0 := RingOfIntegers.ext h
  rw [zero, map_zero] at hx'
  exact hx'.ne_zero rfl

theorem lift_fraction (u : normOne D) :
    ∃ (x : O D) (z : fractions D), IsUnit (modLevel D x) ∧
      IsUnit (modLevel D (star x)) ∧ z.val.val = x.val / star x.val ∧ reduce D z = u := by
  obtain ⟨y, eq⟩ := split_lift D u
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y.val
  have reg : IsUnit (modLevel D x) := hx.symm ▸ y.isUnit
  have reg' : IsUnit (modLevel D (star x)) := reg.map (conjugate D)
  have pos := numerator_ne_zero D x reg
  have nz := star_ne_zero.mpr pos
  let a : (E D)ˣ := Units.mk0 (x.val / star x.val) (div_ne_zero pos nz)
  have norm : a.val * star a.val = 1 := by
    change x.val / star x.val * star (x.val / star x.val) = 1
    rw [star_div₀, star_star, div_mul_div_comm, mul_comm (star _), div_self (mul_ne_zero pos nz)]
  have e : a.val * (star x).val = x.val := div_mul_cancel₀ _ nz
  let z : fractions D := ⟨a, norm, x, star x, reg, reg', e⟩
  refine ⟨x, z, reg, reg', rfl, Subtype.ext (Units.ext (reg'.mul_right_cancel ?_))⟩
  rw [reduce_eq D z x (star x) e]
  change modLevel D x = u.val.val * conjugate D (modLevel D x)
  rw [show modLevel D x = y.val from hx, eq]

theorem reduce_surjective : Function.Surjective (reduce D) := by
  intro u
  obtain ⟨_, z, _, _, _, h⟩ := lift_fraction D u
  exact ⟨z, h⟩

theorem toResidues_surjective : Function.Surjective (toResidues D) :=
  (residueUnits D).surjective.comp (reduce_surjective D)

end Quadratic.Level
end
