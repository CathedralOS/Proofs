import IntegralDifference

noncomputable section
namespace Inequality.Ramification.Balanced
open Module

variable {S : Type} [AddCommGroup S] [Module ℂ S]

open New Short LinearMap Residues

variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
    (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    (card : ∀ i, Nat.card (K i) = D.N) (ρ : Representation ℂ (UnitsAt K) S)

def actions : List (End ℂ S) := (generators K card).map ρ

theorem commute : ∀ A ∈ actions K card ρ, ∀ B ∈ actions K card ρ, Commute A B := by
  intro A h B k
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp k
  exact (Commute.all u v).map ρ

theorem cycles (x : S) :
    x ∈ space K ρ ↔ ∀ A ∈ actions K card ρ, cycleSum (D.N - 1) A x = 0 := by
  simp only [space, Submodule.mem_iInf, mem_ker, actions, List.forall_mem_map]
  constructor
  · intro zero g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    rw [sum_eq]
    exact zero i
  · intro zero i
    rw [← sum_eq K card ρ i]
    exact zero _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem difference_image :
    range (differences (actions K card ρ)) = space K ρ := by
  let _ : NeZero (D.N - 1) := ⟨Nat.sub_ne_zero_of_lt D.N_prime.one_lt⟩
  have periodic : ∀ A ∈ actions K card ρ, A ^ (D.N - 1) = 1 := by
    intro A ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    rw [← map_pow, ← orders K card u hu, pow_orderOf_eq_one, map_one]
  ext x
  exact (Ramification.image _ (commute K card ρ) periodic x).trans (cycles K card ρ x).symm

variable (M : AddSubgroup S) (stable : ∀ u, ∀ x ∈ M, ρ u x ∈ M)

include stable in
theorem invariant : Invariant M (actions K card ρ) := by
  intro A h
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
  exact stable u

include stable card in
theorem residue_span (full : Submodule.span ℂ (M : Set S) = ⊤) :
    Submodule.span ℂ (part M (space K ρ) : Set S) = space K ρ := by
  rw [← difference_image K card]
  exact span_of_range M _ (invariant K card ρ M stable) full

include stable in
theorem residue_multiple {x : S} (mem : x ∈ part M (space K ρ)) :
    ∃ y ∈ M, differences (actions K card ρ) y = ((D.N - 1) ^ D.f : ℕ) • x := by
  have h := scaled_preimage M _ (D.N - 1) (invariant K card ρ M stable)
    (commute K card ρ) mem.1 ((cycles K card ρ x).mp mem.2)
  rwa [actions, List.length_map, Residues.count] at h

end Inequality.Ramification.Balanced
end
