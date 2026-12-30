import FrameNumerator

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

abbrev solutions := (c : Point D hl) → kernel D (testAt D hl c).r (testAt D hl c).inside

theorem finite_solutions : Finite (solutions D hl) := by
  have : Finite (Point D hl) := Grid.finite D hl
  have (c : Point D hl) : Finite (kernel D (testAt D hl c).r (testAt D hl c).inside) :=
    finite_kernel D (testAt D hl c).inside (testAt D hl c).positive
  unfold solutions
  infer_instance

def profile (f : gaugeForms D hl) : solutions D hl :=
  fun c => ⟨_, numerator_ok D hl f c⟩

private theorem residue_eq {K : Type} [Field K] [NumberField K] {t x y z : 𝓞 K}
    (ht : t ≠ 0) (eq : x = z + y) :
    diagonalReduction K t x = diagonalReduction K t y ↔ t ∣ z := by
  rw [eq, map_add, add_eq_right, ← RingHom.mem_ker, diagonal_kernel K ht,
    Ideal.mem_span_singleton]

theorem profile_eq (f g : gaugeForms D hl) :
    profile D hl f = profile D hl g ↔
      ∀ c i, divisor D hl c ∣ numerator D hl (f - g) c i := by
  rw [funext_iff]
  refine forall_congr' fun c => ?_
  rw [Subtype.ext_iff, funext_iff]
  refine forall_congr' fun i => ?_
  have sum := numerator_add D hl (f - g) g c i
  rw [sub_add_cancel] at sum
  exact residue_eq (divisor_ne D hl c) sum

theorem profile_onto : Function.Surjective (profile D hl) := by
  intro z
  choose a ha using fun (c : Point D hl) i =>
    diagonal_surjective (E D) (divisor_ne D hl c) ((z c).val i)
  let R := read D hl (chosen D hl)
  let v := fun p : Slot D hl =>
    (liftInteger D (divisor D hl p.1))⁻¹ * liftInteger D (a p.1 p.2)
  let f := R.symm v
  have value (c : Point D hl) (i : BasisIndex D) :
      liftInteger D (divisor D hl c) * read D hl (chosen D hl) f (c, i) = liftInteger D (a c i) := by
    have nz : liftInteger D (divisor D hl c) ≠ 0 :=
      fun h => divisor_ne D hl c (lift_injective D (h.trans (map_zero _).symm))
    change _ * R (R.symm v) (c, i) = _
    rw [LinearEquiv.apply_symm_apply]
    exact mul_inv_cancel_left₀ nz _
  have ok : GaugeIntegral D hl f := by
    rw [test_read]
    intro c
    have eq : residueVector D (divisor D hl c) (a c) = (z c).val := funext (ha c)
    exact ⟨a c, eq.symm ▸ (z c).property, value c⟩
  let g : gaugeForms D hl := ⟨f, ok⟩
  have eq (c : Point D hl) (i : BasisIndex D) : numerator D hl g c i = a c i :=
    lift_injective D ((numerator_value D hl g c i).trans (value c i))
  refine ⟨g, funext fun c => Subtype.ext (funext fun i => ?_)⟩
  exact (congrArg (diagonalReduction (E D) (divisor D hl c)) (eq c i)).trans (ha c i)

end Inequality.Ramification.Localize
end
