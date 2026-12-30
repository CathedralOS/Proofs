import ResidueUnits

noncomputable section
namespace Quadratic.Level
open New NumberField Ideal Inequality.Ramification.Residues
attribute [local instance] residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (fields cutoff))

theorem norm_iff (x : O D) :
    x * star x - 1 ∈ modulus D ↔
    Ideal.Quotient.mk (modulus D) x * conjugate D (Ideal.Quotient.mk (modulus D) x) = 1 := by
  rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, map_one, map_mul]
  rfl

def unitOf (x : O D) (h : x * star x - 1 ∈ modulus D) : normOne D :=
  let y := Ideal.Quotient.mk (modulus D) x
  let e := (norm_iff D x).mp h
  let u : (ModN D)ˣ := ⟨y, conjugate D y, e, (mul_comm _ _).trans e⟩
  ⟨u, (normOne_iff D u).mpr e⟩

-- The simultaneous lifting problem uses a norm condition modulo N.
-- It imposes no equality of norms in the number field itself.
theorem lift (v : UnitsAt (residue D)) :
    ∃ x : O D, x * star x - 1 ∈ modulus D ∧
      ∀ i, Ideal.Quotient.mk (primeAt D i) x = (v i).val := by
  obtain ⟨u, rfl⟩ := (residueUnits D).surjective v
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective u.val.val
  refine ⟨x, (norm_iff D x).mpr ?_, fun i => (reduction D u x hx.symm i).symm⟩
  rw [hx]
  exact (normOne_iff D u.val).mp u.property

theorem kernel_iff (x : O D) (h : x * star x - 1 ∈ modulus D) :
    (∀ i, x - 1 ∈ primeAt D i) ↔ x - 1 ∈ modulus D := by
  let u := unitOf D x h
  have rep : u.val.val = Ideal.Quotient.mk (modulus D) x := rfl
  rw [← kernel D u x rep]
  constructor
  · intro atPlace
    funext i
    apply Units.ext
    rw [reduction D u x rep i]
    exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr (atPlace i)
  · intro e i
    rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← reduction D u x rep i, e, map_one]
    rfl

end Quadratic.Level
end
