import FrameClearing

noncomputable section
namespace Inequality.Ramification.Localize
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
open _root_.Inequality.Ramification.Symmetric
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

open IsDedekindDomain HeightOneSpectrum Frames

abbrev Place := HeightOneSpectrum (O D)
abbrev Completion (w : Place D) := w.adicCompletion (E D)

/-- At a finite place w, the weight τ reads its component over the pulled-back
    prime and uses the extension of the conjugated cyclotomic automorphism. -/
def weightMap (w : Place D) (τ : Label D) : A D →+* Completion D w :=
  let f := conjugateAt D τ
  let u := pullPlace f w
  let e := atCompletion f (w := w) rfl
  { toFun x := e (x u)
    map_zero' := map_zero e
    map_one' := map_one e
    map_add' x y := map_add e (x u) (y u)
    map_mul' x y := map_mul e (x u) (y u) }

theorem weightMap_field (w : Place D) (τ : Label D) (x : E D) :
    weightMap D w τ (embed D x) =
      algebraMap (E D) (Completion D w) (conjugateAt D τ x) :=
  atCompletion_field (conjugateAt D τ) (w := w) rfl x

theorem weightMap_integral (w : Place D) (τ : Label D) {x : A D} (h : x ∈ integers (E D)) :
    weightMap D w τ x ∈ w.adicCompletionIntegers (E D) :=
  atCompletion_integral (conjugateAt D τ) (w := w) rfl (h _)

def localMatrix (w : Place D) (Z : Mat D (A D)) :
    Matrix (BasisIndex D) (BasisIndex D) (Completion D w) :=
  Matrix.of fun s t => ∏ τ, orbitEntry (Z.map (weightMap D w τ)) (s τ) (t τ)

theorem local_mul (w : Place D) (Y Z : Mat D (A D)) :
    localMatrix D w (Y * Z) = localMatrix D w Y * localMatrix D w Z := by
  apply Matrix.ext; intro s t
  simp only [localMatrix, Matrix.of_apply, Matrix.map_mul, orbit_mul,
    Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem local_field (w : Place D) (Y : Mat D (E D)) :
    localMatrix D w (Y.map (embed D)) =
      (arithmeticSchur D Y).map (algebraMap (E D) (Completion D w)) := by
  apply Matrix.ext; intro s t
  have eq (τ : Label D) : (Y.map (embed D)).map (weightMap D w τ) =
      (Y.map (conjugateAt D τ)).map (algebraMap (E D) (Completion D w)) := by
    apply Matrix.ext; intro i j
    exact weightMap_field D w τ (Y i j)
  simp only [localMatrix, eq, Matrix.of_apply, Matrix.map_apply,
    arithmeticSchur, map_prod, map_orbit]

theorem local_integral (w : Place D) {Z : Mat D (A D)} (inside : Integral Z)
    (s t : BasisIndex D) : localMatrix D w Z s t ∈ w.adicCompletionIntegers (E D) := by
  rw [localMatrix, Matrix.of_apply]
  apply (w.adicCompletionIntegers (E D)).prod_mem
  intro τ _
  unfold orbitEntry
  apply (w.adicCompletionIntegers (E D)).sum_mem
  intro y _
  split_ifs
  · exact (w.adicCompletionIntegers (E D)).prod_mem
      (fun _ _ => weightMap_integral D w τ (inside _ _))
  · exact (w.adicCompletionIntegers (E D)).zero_mem

/-- Read a raw vector in the completion, then apply the matrix of the
    inverse point. This tests all entries in the valuation ring. -/
def IntegralAt (X : Ambient D) (v : BasisIndex D → E D) (w : Place D) : Prop :=
  ∀ s, (localMatrix D w (X⁻¹).val *ᵥ (algebraMap (E D) (Completion D w) ∘ v)) s ∈
    w.adicCompletionIntegers (E D)

def GaugeIntegral (f : SourceForms D hl) : Prop :=
  ∀ X : Ambient D, ∃ v : BasisIndex D → E D,
    f.val X = normalized D (fixedLift D ∘ v) ∧ ∀ w, IntegralAt D X v w

end Inequality.Ramification.Localize
end
