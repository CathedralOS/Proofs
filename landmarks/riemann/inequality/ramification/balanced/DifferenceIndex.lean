import ResidueSpan
import ExactRank
import Mathlib.GroupTheory.IndexNSmul

noncomputable section
namespace Inequality.Ramification.Balanced
open Module

variable {S : Type} [AddCommGroup S] [Module ℂ S]

open New Short Residues

variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
    (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    (card : ∀ i, Nat.card (K i) = D.N) (ρ : Representation ℂ (UnitsAt K) S)
    (M : AddSubgroup S) (stable : ∀ u, ∀ x ∈ M, ρ u x ∈ M)

def generated := M.map (differences (actions K card ρ)).toAddMonoidHom

include stable in
theorem generated_le : generated K card ρ M ≤ part M (space K ρ) := by
  rintro _ ⟨x, mem, rfl⟩
  refine ⟨difference_mem M _ (invariant K card ρ M stable) mem, ?_⟩
  change differences (actions K card ρ) x ∈ space K ρ
  rw [← difference_image K card]
  exact ⟨x, rfl⟩

include stable in
theorem multiple_le :
    (part M (space K ρ)).map (nsmulAddMonoidHom ((D.N - 1) ^ D.f)) ≤ generated K card ρ M := by
  rintro _ ⟨x, mem, rfl⟩
  exact residue_multiple K card ρ M stable mem

include stable in
theorem difference_index [Module.Finite ℤ M] [Module.Free ℤ M] :
    let B := part M (space K ρ)
    (generated K card ρ M).relIndex B ∣ ((D.N - 1) ^ D.f) ^ finrank ℤ B := by
  let B := part M (space K ρ)
  have : Module.Finite ℤ B.toIntSubmodule := part_finite M _
  have : Module.Free ℤ B.toIntSubmodule := part_free M _
  have h := AddSubgroup.relIndex_dvd_of_le_left B (multiple_le K card ρ M stable)
  rw [AddSubgroup.relIndex_map_nsmul _ B] at h
  exact h

end Inequality.Ramification.Balanced
end
