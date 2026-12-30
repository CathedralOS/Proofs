import FrameIndex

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

/-- One integral section for each solution of the finite systems. -/
def correction (z : solutions D hl) : gaugeForms D hl :=
  (profile_onto D hl z).choose

variable [Fintype (standardLevel D hl).Points]

theorem decomposition (f : gaugeForms D hl) :
    ∃ a : Slot D hl → O D, f =
      combinations D hl (chosen D hl) a + correction D hl (profile D hl f) := by
  have h := (profile_kernel D hl _).mp ((profile_eq D hl f
    (correction D hl (profile D hl f))).mp (profile_onto D hl (profile D hl f)).choose_spec.symm)
  obtain ⟨a, ha⟩ := h
  exact ⟨a, sub_eq_iff_eq_add.mp ha.symm⟩

omit [Fintype (standardLevel D hl).Points] in
private theorem integer_multiples {V : Type} [AddCommGroup V] [Module ℂ V]
    (H : AddSubgroup V) (v : V)
    (tests : ∀ i, liftInteger D (RingOfIntegers.basis (E D) i) • v ∈ H) (a : O D) :
    liftInteger D a • v ∈ H := by
  let b := RingOfIntegers.basis (E D)
  rw [← b.sum_repr a, map_sum, Finset.sum_smul]
  apply H.sum_mem
  intro i _
  rw [map_zsmul (liftInteger D), smul_assoc]
  exact H.zsmul_mem (tests i) _

/-- Inclusion in any additive target is equivalent to checking two finite
    families, the integral basis multiples and the residue corrections. -/
theorem inclusion_iff (H : AddSubgroup (SourceForms D hl)) :
    gaugeForms D hl ≤ H ↔
      (∀ (p : Slot D hl) i,
        liftInteger D (RingOfIntegers.basis (E D) i) • generator D hl (chosen D hl) p ∈ H) ∧
      ∀ z : solutions D hl, (correction D hl z).val ∈ H := by
  constructor
  · intro h
    exact ⟨fun p i => h (gauge_smul D hl _ (gauge_generator D hl (chosen D hl) p)),
      fun z => h (correction D hl z).property⟩
  · rintro ⟨columns, extra⟩ f hf
    let g : gaugeForms D hl := ⟨f, hf⟩
    obtain ⟨a, eq⟩ := decomposition D hl g
    change g.val ∈ H
    rw [eq]
    exact H.add_mem
      (H.sum_mem fun p _ => integer_multiples D H _ (columns p) (a p))
      (extra (profile D hl g))

end Inequality.Ramification.Localize
end
