import GaugeIndex

noncomputable section
namespace Inequality.Ramification.Localize
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
open _root_.Inequality.Ramification.Symmetric
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

open Frames

variable (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

open scoped Classical

theorem profile_add (f g : gaugeForms D hl) (c : Point D hl) (i : BasisIndex D) :
    (profile D hl (f + g) c).val i = (profile D hl f c).val i + (profile D hl g c).val i := by
  let e := diagonalReduction (E D) (divisor D hl c)
  exact (congrArg e (numerator_add D hl f g c i)).trans (map_add e _ _)

variable [Fintype (standardLevel D hl).Points]

theorem read_combination (a : Slot D hl → O D) (p : Slot D hl) :
    read D hl (chosen D hl) (combinations D hl (chosen D hl) a).val p = liftInteger D (a p) := by
  let R := read D hl (chosen D hl)
  let F := generator D hl (chosen D hl)
  have atom (i : Slot D hl) : R (F i) = Pi.single i 1 := by
    simp [R, F, generator]
  change R (∑ i, liftInteger D (a i) • F i) p = _
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem p (mem_univ p)]
  · simp [map_smul, atom]
  · intro i _ ne
    simp [map_smul, atom, Pi.single_eq_of_ne ne.symm]

/-- Precisely the integral combinations of the short-frame columns have
    zero residue. -/
theorem profile_kernel (f : gaugeForms D hl) :
    (∀ c i, divisor D hl c ∣ numerator D hl f c i) ↔
      f ∈ (combinations D hl (chosen D hl)).range := by
  constructor
  · intro h
    choose a ha using h
    refine ⟨fun p => a p.1 p.2, Subtype.ext ((read D hl (chosen D hl)).injective ?_)⟩
    funext p
    rw [read_combination]
    have nz : liftInteger D (divisor D hl p.1) ≠ 0 :=
      fun h => divisor_ne D hl p.1 (lift_injective D (h.trans (map_zero _).symm))
    apply mul_left_cancel₀ nz
    rw [← map_mul, ← ha, numerator_value]
  · rintro ⟨a, rfl⟩ c i
    refine ⟨a (c, i), lift_injective D ?_⟩
    rw [numerator_value, read_combination, map_mul]

omit [Fintype (standardLevel D hl).Points] in
private def classes {G S : Type} [AddCommGroup G] (H : AddSubgroup G)
    (p : G → S) (onto : Function.Surjective p)
    (same : ∀ f g, p f = p g ↔ f - g ∈ H) : G ⧸ H ≃ S := by
  let lift := fun z => (onto z).choose
  have eq (z) : p (lift z) = z := (onto z).choose_spec
  let rep := fun z => QuotientAddGroup.mk' H (lift z)
  refine (Equiv.ofBijective rep ⟨?_, ?_⟩).symm
  · intro a b h
    exact (eq a).symm.trans
      (((same (lift a) (lift b)).mpr (QuotientAddGroup.eq_iff_sub_mem.mp h)).trans (eq b))
  · intro z
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective H z
    refine ⟨p f, QuotientAddGroup.eq_iff_sub_mem.mpr ?_⟩
    exact (same _ _).mp (eq _)

def latticeQuotient :
    (gaugeForms D hl ⧸ (combinations D hl (chosen D hl)).range) ≃ solutions D hl :=
  classes _ (profile D hl) (profile_onto D hl) (fun f g =>
    (profile_eq D hl f g).trans (profile_kernel D hl (f - g)))

theorem finite_index :
    Finite (gaugeForms D hl ⧸ (combinations D hl (chosen D hl)).range) := by
  have := finite_solutions D hl
  exact Finite.of_equiv _ (latticeQuotient D hl).symm

end Inequality.Ramification.Localize
end
