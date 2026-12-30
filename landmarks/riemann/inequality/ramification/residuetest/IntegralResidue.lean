import QuotientSize
import GaugeDenominator

noncomputable section
namespace Quadratic.Level.Finite
open NumberField IsDedekindDomain HeightOneSpectrum

variable (K : Type) [Field K] [NumberField K]

def component (w : Place K) : integers K →+* w.adicCompletion K where
  toFun x := x.val w
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Dividing by a fixed nonzero integer preserves integrality at all
    places exactly when the numerator has zero reduction. -/
theorem integral_fraction {t : 𝓞 K} (ht : t ≠ 0) (x : integers K)
    (y : (w : Place K) → w.adicCompletion K)
    (eq : ∀ w, component K w x = algebraMap K (w.adicCompletion K) t.val * y w) :
    (∀ w, y w ∈ w.adicCompletionIntegers K) ↔ reduce K t x = 0 := by
  rw [reduce_zero_iff]
  constructor
  · intro h
    let z := assemble K (fun w => ⟨y w, h w⟩)
    exact ⟨z.val, z.property, FiniteAdeleRing.ext K (fun w => (eq w).symm)⟩
  · rintro ⟨z, hz, e⟩ w
    have nz : t.val ≠ 0 := fun h => ht (RingOfIntegers.ext h)
    have nonzero := (map_ne_zero (algebraMap K (w.adicCompletion K))).mpr nz
    have he : algebraMap K (w.adicCompletion K) t.val * z w = component K w x :=
      congrArg (fun u : Adeles K => u w) e
    rw [← mul_left_cancel₀ nonzero (he.trans (eq w))]
    exact hz w

end Quadratic.Level.Finite
end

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

/-- A single integral adelic matrix records the coefficient action at all places. -/
def adelicMatrix {Z : Mat D (A D)} (h : Integral Z) :
    Matrix (BasisIndex D) (BasisIndex D) (integers (E D)) :=
  Matrix.of fun i j =>
    assemble (E D) (fun w => ⟨localMatrix D w Z i j, local_integral D w h i j⟩)

abbrev Raw := BasisIndex D → E D
def liftValues (a : Values D) : Raw D := fun i => (a i).val

def residueMatrix (t : O D) {Z : Mat D (A D)} (h : Integral Z) :=
  (adelicMatrix D h).map (reduce (E D) t)

def residueVector (t : O D) (a : Values D) :=
  diagonalReduction (E D) t ∘ a

/-- A matrix test over the finite quotient for an integral numerator
    and a scalar denominator. -/
theorem residual_iff {t : O D} (ht : t ≠ 0) {Z : Mat D (A D)} (h : Integral Z)
    {u : Raw D} {a : Values D} (num : t.val • u = liftValues D a) :
    (∀ w : Place D, ∀ s, (localMatrix D w Z *ᵥ
      (algebraMap (E D) (Completion D w) ∘ u)) s ∈ w.adicCompletionIntegers (E D)) ↔
      residueMatrix D t h *ᵥ residueVector D t a = 0 := by
  let x := adelicMatrix D h *ᵥ (integer (E D) ∘ a)
  have eq (s : BasisIndex D) (w : Place D) :
      component (E D) w (x s) = algebraMap (E D) (Completion D w) t.val *
        (localMatrix D w Z *ᵥ (algebraMap (E D) (Completion D w) ∘ u)) s := by
    let e := algebraMap (E D) (Completion D w)
    have hu : e ∘ liftValues D a = e t.val • (e ∘ u) := by
      rw [← num]
      exact funext fun i => map_mul e t.val (u i)
    rw [show x = adelicMatrix D h *ᵥ (integer (E D) ∘ a) from rfl, RingHom.map_mulVec]
    change (localMatrix D w Z *ᵥ (e ∘ liftValues D a)) s = _
    rw [hu, Matrix.mulVec_smul, Pi.smul_apply]
    rfl
  rw [forall_comm, funext_iff]
  refine forall_congr' fun s => ?_
  rw [integral_fraction (E D) ht (x s) _ (eq s)]
  exact iff_of_eq (congrArg (· = 0)
    ((reduce (E D) t).map_mulVec (adelicMatrix D h) (integer (E D) ∘ a) s))

end Inequality.Ramification.Localize
end
