import ProbeColumns

noncomputable section
namespace Inequality.Divisibility.Minors
open Matrix Finset Adic

variable {n : ℕ} {I : Type} (v : Adic.Place)

private theorem count_weight (s : Fin n → Fin n ⊕ I) (b : ℝ) :
    ∏ j, weight b (s j) = b ^ (univ.filter fun j => (s j).isRight).card := by
  have h (j : Fin n) : weight b (s j) = if (s j).isRight then b else 1 := by
    cases s j <;> rfl
  rw [← prod_const, prod_filter]
  exact prod_congr rfl fun j _ => h j

private theorem small_unit {b : ℝ} (pos : 0 < b) :
    ∃ a : ℂ, 0 < value v a ∧ value v a ≤ b := by
  have prime_big : 1 < (prime v : ℝ) := by exact_mod_cast v.below.property.one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one pos (inv_lt_one_of_one_lt₀ prime_big)
  refine ⟨(prime v : ℂ) ^ k, ?_⟩
  rw [map_pow, here]
  exact ⟨by positivity, hk.le⟩

/-- Replace an arbitrary real cap by an attainable smaller cap.
    Each determinant with m probe columns asks for an m-th root. -/
theorem attainable [Finite I] {z : integers v} {b : ℝ} {x : I → Vec n}
    (pos : 0 < b) (h : Bound v z b x) :
    ∃ a : ℂ, 0 < value v a ∧ value v a ≤ b ∧ Bound v z (value v a) x := by
  classical
  let S := Fin n → Fin n ⊕ I
  let m (s : S) := (univ.filter fun j => (s j).isRight).card
  let d (s : S) := (z : ℂ) * (select (augment x) s).det
  obtain ⟨a, ha, small⟩ := small_unit v pos
  have need (s : S) : ∃ t : ℂ, value v t ≤ b ∧ value v (d s) ≤ value v t ^ m s := by
    have cost : value v (d s) ≤ b ^ m s := (h s).trans_eq (count_weight s b)
    by_cases zero : m s = 0
    · exact ⟨a, small, by rw [zero, pow_zero]; simpa only [zero, pow_zero] using cost⟩
    obtain ⟨t, eq⟩ := IsAlgClosed.exists_pow_nat_eq (d s) (Nat.pos_of_ne_zero zero)
    rw [← eq, map_pow] at cost
    exact ⟨t, le_of_pow_le_pow_left₀ zero pos.le cost, by rw [← eq, map_pow]⟩
  choose t ht ht' using need
  let _ := Fintype.ofFinite S
  let choices := insert a (univ.image t)
  obtain ⟨c, hc, best⟩ := exists_max_image choices (value v) (insert_nonempty a _)
  refine ⟨c, ha.trans_le (best a (mem_insert_self _ _)), ?_, fun s => ?_⟩
  · rcases mem_insert.mp hc with rfl | hc
    · exact small
    obtain ⟨s, _, rfl⟩ := mem_image.mp hc
    exact ht s
  · rw [count_weight]
    exact (ht' s).trans (pow_le_pow_left₀ (nonneg v _) (best (t s)
      (mem_insert_of_mem (mem_image_of_mem t (mem_univ s)))) _)

end Inequality.Divisibility.Minors
end
