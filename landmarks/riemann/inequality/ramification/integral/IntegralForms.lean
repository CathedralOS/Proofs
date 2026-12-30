import IntegralVectors

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

theorem multiply_clear {n r : ℕ} {X Y : Ambient D}
    (hx : Clears (n : O D) X.val) (hy : Clears (r : O D) Y.val) :
    Clears ((↑(n * r) : O D)) (X * Y).val := by
  intro i j
  change embed D (↑(n * r) : E D) * (X.val * Y.val) i j ∈ integers (E D)
  rw [Nat.cast_mul, map_mul, Matrix.mul_apply, Finset.mul_sum]
  apply (integers (E D)).sum_mem
  intro k _
  rw [mul_mul_mul_comm]
  exact (integers (E D)).mul_mem (hx i k) (hy k j)

theorem chosen_clear {Y : Ambient D} (h : Y ∈ (standard D).chosen) :
    Clears ((1 : ℕ) : O D) Y.val := by
  have hold : Congruence.Holds (Quadratic.Level.Finite.scale D) Y.val := h.1
  intro i j
  obtain ⟨a, ha, eq⟩ := hold i j
  have sub : (Y.val - 1) i j ∈ integers (E D) := by
    rw [← eq]
    exact (integers (E D)).mul_mem ((diagonal_iff _ _).mpr ⟨_, rfl⟩) ha
  have one : (1 : Mat D (A D)) i j ∈ integers (E D) := by
    by_cases e : i = j <;> simp [Matrix.one_apply, e]
  have add := (integers (E D)).add_mem sub one
  rw [Matrix.sub_apply, sub_add_cancel] at add
  change embed D ((1 : ℕ) : E D) * Y.val i j ∈ integers (E D)
  simpa using add

theorem right_clear {n : ℕ} {X Y : Ambient D} (hx : Clears (n : O D) X.val)
    (hy : Y ∈ (standard D).chosen) : Clears (n : O D) (X * Y).val := by
  simpa only [mul_one] using multiply_clear D hx (chosen_clear D hy)

abbrev SourceForms := (standardLevel D hl).forms (sourceAction D)

/-- Test all finite representatives with every natural common denominator.
    No choice of representatives enters the definition. -/
def IntegralForm (f : SourceForms D hl) : Prop :=
  ∀ n : ℕ, ∀ X : Ambient D, Clears (n : O D) X.val →
    (n : ℂ) ^ totalDegree D • f.val X ∈ Set.range (integralVector D)

theorem right_stable {f h : SourceForms D hl} {Y : Ambient D}
    (hy : Y ∈ (standard D).chosen) (move : ∀ X, h.val X = f.val (X * Y))
    (integral : IntegralForm D hl f) : IntegralForm D hl h := by
  intro n X clear
  rw [move]
  exact integral n _ (right_clear D clear hy)

variable {r : ℕ} (R : Representatives (standard D) hl (r : O D))

include R in
theorem decompose_clear (n : ℕ) (X : Ambient D) (hx : Clears (n : O D) X.val) :
    ∃ a : (standard D).rational, ∃ k : (standard D).level,
      X = a.val * R.rep ((standardLevel D hl).point X) * k.val ∧
      Clears ((↑(n * r) : O D)) a.val.val := by
  let c := (standardLevel D hl).point X
  obtain ⟨a, ha, k, hk, eq⟩ := DoubleCoset.eq.mp (R.projection c)
  refine ⟨⟨a, ha⟩, ⟨k, hk⟩, eq, ?_⟩
  have h : k⁻¹ ∈ (standard D).chosen := (standard D).chosen.inv_mem ((standardLevel D hl).small hk)
  have back : Clears (r : O D) ((R.rep c)⁻¹).val := R.backward c
  have left : X * k⁻¹ * (R.rep c)⁻¹ = a := by
    change X = a * R.rep c * k at eq
    rw [eq, mul_inv_cancel_right, mul_inv_cancel_right]
  simpa only [left] using multiply_clear D (right_clear D hx h) back

theorem from_representatives (f : SourceForms D hl)
    (ok : ∀ c, f.val (R.rep c) ∈ Set.range (integralVector D)) :
    IntegralForm D hl ((r : ℂ) ^ totalDegree D • f) := by
  intro n X clear
  obtain ⟨a, k, eq, ha⟩ := decompose_clear D hl R n X clear
  let c := (standardLevel D hl).point X
  change (n : ℂ) ^ totalDegree D • (r : ℂ) ^ totalDegree D • f.val X ∈ _
  have move : f.val X = sourceAction D a (f.val (R.rep c)) :=
    (congrArg f.val eq).trans (f.property a (R.rep c) k)
  obtain ⟨v, val⟩ := ok c
  rw [move, ← val, ← mul_smul, ← mul_pow, ← Nat.cast_mul]
  exact ⟨_, translate_integral D hl a ha v⟩

end Inequality.Ramification.Symmetric
end
