import MaximalTests
import BoundCertificate

noncomputable section
namespace Inequality.Divisibility.Minors
open Matrix Adic Finset

variable {t n : ℕ} {I J : Type} (v : Adic.Place) (φ : I → Vec t →ₗ[ℂ] ℂ)

/-- A bounded discrete set of possible determinant sizes, enumerated
    in decreasing order. No finiteness assumption on the indexing set. -/
def Levels : Prop :=
  ∃ level : ℕ → ℝ, Antitone level ∧ ∀ s, IsUnit (select (rows φ) s).det →
    ∃ m, value v (select (rows φ) s).det = level m

theorem exists_basis (span : ∃ s, IsUnit (select (rows φ) s).det) (h : Levels v φ) :
    ∃ s, Dominates v φ s := by
  classical
  obtain ⟨level, decreasing, bound⟩ := h
  let realizes (m : ℕ) := ∃ s, IsUnit (select (rows φ) s).det ∧
    value v (select (rows φ) s).det = level m
  have some_level : ∃ m, realizes m := by
    obtain ⟨s, hs⟩ := span
    obtain ⟨m, hm⟩ := bound s hs
    exact ⟨m, s, hs, hm⟩
  obtain ⟨s, hs, best⟩ := Nat.find_spec some_level
  refine ⟨s, hs, fun j i => ?_⟩
  let r := Function.update s j i
  by_cases hr : IsUnit (select (rows φ) r).det
  · obtain ⟨m, hm⟩ := bound r hr
    exact hm.le.trans ((decreasing (Nat.find_min' some_level ⟨r, hr, hm⟩)).trans best.ge)
  · have zero := not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr hr)
    change value v (select (rows φ) r).det ≤ _
    rw [zero, map_zero]
    exact nonneg v _

theorem restrict_bound {b : ℝ} {z : integers v} {x : I → Vec n}
    (h : Bound v z b x) (f : J → I) : Bound v z b (x ∘ f) := by
  intro s
  let r := Sum.map (id : Fin n → Fin n) f ∘ s
  have eq : select (augment (x ∘ f)) s = select (augment x) r := by
    ext i j
    change augment (x ∘ f) (s j) i = augment x (Sum.map id f (s j)) i
    cases s j <;> rfl
  rw [eq]
  refine (h r).trans_eq (prod_congr rfl fun j _ => ?_)
  unfold r
  rw [Function.comp_apply]
  cases s j <;> rfl

/-- A single selection suffices for all vectors, at all nonnegative caps. -/
theorem finite_tests (span : ∃ s, IsUnit (select (rows φ) s).det) (h : Levels v φ) :
    ∃ F : Finset (Vec t →ₗ[ℂ] ℂ), F.card ≤ t ∧
      (∀ f ∈ F, ∃ i, φ i = f) ∧ ∀ x b, 0 ≤ b →
      ((∀ f ∈ F, value v (f x) ≤ b) ↔ ∀ i, value v (φ i x) ≤ b) := by
  classical
  obtain ⟨s, hs⟩ := exists_basis v φ span h
  refine ⟨univ.image (φ ∘ s), card_image_le.trans (by simp), ?_, fun x b pos => ?_⟩
  · intro f hf
    obtain ⟨j, _, rfl⟩ := mem_image.mp hf
    exact ⟨s j, rfl⟩
  · rw [compress v φ hs x pos]
    simp only [forall_mem_image, mem_univ, forall_const, Function.comp_apply]

end Inequality.Divisibility.Minors
end
