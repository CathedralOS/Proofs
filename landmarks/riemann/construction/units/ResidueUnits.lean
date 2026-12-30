import SplitUnits

noncomputable section
namespace Quadratic.Level
open New NumberField Ideal Inequality.Ramification.Residues
attribute [local instance] residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (fields cutoff))

abbrev ModN := O D ⧸ modulus D

def normOne : Subgroup (ModN D)ˣ := Split.normOne (Units.map (conjugate D).toMonoidHom)

theorem normOne_iff (u : (ModN D)ˣ) :
    u ∈ normOne D ↔ u.val * conjugate D u.val = 1 := by
  change u * Units.map (conjugate D).toMonoidHom u = 1 ↔ _
  exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩

def twoSides : (ModN D)ˣ ≃* (LocalRingProduct D)ˣ × (LocalRingProduct D)ˣ :=
  (Units.mapEquiv (decompose D).toMulEquiv).trans MulEquiv.prodUnits

theorem swap_units (x : (ModN D)ˣ) :
    twoSides D (Units.map (conjugate D).toMonoidHom x) = (twoSides D x).swap :=
  Prod.ext (Units.ext (congrArg Prod.fst (swap D x.val)))
    (Units.ext (congrArg Prod.snd (swap D x.val)))

def residueUnits : normOne D ≃* UnitsAt (residue D) :=
  (Split.equivalence _ _ (swap_units D)).trans MulEquiv.piUnits

theorem reduction (u : normOne D) (x : O D)
    (rep : u.val.val = Ideal.Quotient.mk (modulus D) x) (i : Fin (size D)) :
    (residueUnits D u i).val = Ideal.Quotient.mk (primeAt D i) x := by
  change (decompose D u.val.val).1 i = _
  rw [rep]
  rfl

theorem kernel (u : normOne D) (x : O D)
    (rep : u.val.val = Ideal.Quotient.mk (modulus D) x) :
    residueUnits D u = 1 ↔ x - 1 ∈ modulus D := by
  rw [← map_one (residueUnits D), (residueUnits D).injective.eq_iff,
    ← Ideal.Quotient.mk_eq_mk_iff_sub_mem, map_one, ← rep]
  exact ⟨fun h => congrArg (fun a : normOne D => a.val.val) h,
    fun h => Subtype.ext (Units.ext h)⟩

end Quadratic.Level
end
