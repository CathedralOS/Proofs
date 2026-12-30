import BasisColength

noncomputable section
namespace Inequality.Ramification.Localize
open New Quadratic.Level Quadratic.Level.Finite Residues Definite Denominators Module
attribute [local instance] Quadratic.Level.residueClass adelicStar

theorem free_comap {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (inj : Function.Injective f) (L : AddSubgroup B)
    [Module.Finite ℤ L] [Module.Free ℤ L] :
    Module.Finite ℤ (L.comap f) ∧ Module.Free ℤ (L.comap f) := by
  let m := ((f.comp (L.comap f).subtype).codRestrict L (fun x => x.prop)).toIntLinearMap
  have inject : Function.Injective m :=
    fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))
  have fin := Module.Finite.of_injective m inject
  have torsion : Module.IsTorsionFree ℤ (L.comap f) :=
    inject.moduleIsTorsionFree m (map_smul m)
  exact ⟨fin, inferInstance⟩

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

theorem source_free :
    Module.Finite ℤ (gauge D hl) ∧ Module.Free ℤ (gauge D hl) := by
  have finite := (gauge_free D hl).1
  have free := (gauge_free D hl).2
  exact free_comap (Symmetric.toForms D hl).toLinearMap.toAddMonoidHom
    (Symmetric.toForms D hl).injective (gaugeForms D hl)

end Inequality.Ramification.Localize
end
