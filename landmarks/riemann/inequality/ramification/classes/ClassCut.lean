import TranslateForms

noncomputable section
namespace Inequality.Ramification
open Module LinearMap New Residues

theorem finitePoints {H S : Type} [Group H] [AddCommGroup S] [Module ℂ S]
    [FiniteDimensional ℂ S] {L : Levels H} {n : ℕ} [NeZero n]
    (ρ : Representation ℂ L.rational (Vec n)) (e : S ≃ₗ[ℂ] L.forms ρ) :
    Finite L.Points := by
  classical
  let _ := (e.trans (L.evaluate ρ)).finiteDimensional
  let basis := Pi.basisFun ℂ (Fin n)
  have h := Pi.linearIndependent_single (fun _ : L.Points => ⇑basis) fun _ => basis.linearIndependent
  exact (h.comp (fun x : L.Points => ⟨x, 0⟩) (by
    intro x y eq
    exact congrArg Sigma.fst eq)).finite

namespace Residues
variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
  (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  {S : Type} [AddCommGroup S] [Module ℂ S]
  (τ : Representation ℂ (UnitsAt K) S)
open scoped Classical

/-- Build the ramified space inside the full source, before choosing
    any coordinates for the restricted forms. -/
def space : Submodule ℂ S :=
  ⨅ i, ker (∑ u : (K i)ˣ, τ (place K i u))

variable [FiniteDimensional ℂ S]

def restriction : Vec (finrank ℂ (space K τ)) →ₗ[ℂ] S :=
  (space K τ).subtype ∘ₗ (finBasis ℂ (space K τ)).equivFun.symm.toLinearMap

theorem injective : Function.Injective (restriction K τ) :=
  (space K τ).subtype_injective.comp (finBasis ℂ (space K τ)).equivFun.symm.injective

theorem equations : Equations K τ (restriction K τ) := by
  intro v
  rw [restriction, range_comp_of_range_eq_top _ (LinearEquiv.range _), Submodule.range_subtype]
  simp only [space, Submodule.mem_iInf, mem_ker]

end Residues
end Inequality.Ramification
end
