import ProbeColumns

noncomputable section
namespace Inequality.Divisibility.Minors
open Matrix Finset Adic

variable {n : ℕ} {J : Type} (v : Adic.Place)
    (y : J → Vec n) (w : J → ℝ)

/-- A positive pivot and one inequality for each replacement.
    No division or rounding is needed to check a proposed pivot. -/
structure Pivot (s : Fin n → J) : Prop where
  positive : 0 < value v (select y s).det
  exchange : ∀ i a, value v ((select y s).updateCol i (y a)).det * w (s i) ≤
    value v (select y s).det * w a

private theorem updated (s : Fin n → J) (i : Fin n) (a : J) :
    (∏ j, w (Function.update s i a j)) = w a * ∏ j ∈ univ \ {i}, w (s j) := by
  have e : (fun j => w (Function.update s i a j)) =
      Function.update (fun j => w (s j)) i (w a) := by
    funext j
    by_cases h : j = i <;> simp [h]
  simpa only [← e] using prod_update_of_mem (mem_univ i) (fun j => w (s j)) (w a)

theorem pivot_exists [Finite J] (hw : ∀ a, 0 < w a) (start : Fin n → J)
    (hs : 0 < value v (select y start).det) : ∃ s, Pivot v y w s := by
  classical
  let _ := Fintype.ofFinite J
  let total (t : Fin n → J) := ∏ j, w (t j)
  have pos (t) : 0 < total t := prod_pos fun _ _ => hw _
  obtain ⟨s, _, best⟩ := exists_max_image univ
    (fun t => value v (select y t).det / total t) ⟨start, mem_univ _⟩
  have pivot := (div_pos hs (pos start)).trans_le (best start (mem_univ _))
  refine ⟨s, (div_pos_iff_of_pos_right (pos s)).mp pivot, ?_⟩
  intro i a
  have cmp := (div_le_div_iff₀ (pos _) (pos s)).mp (best (Function.update s i a) (mem_univ _))
  have cost : total s = w (s i) * ∏ j ∈ univ \ {i}, w (s j) := by
    simpa [total] using updated w s i (s i)
  have rest : 0 < ∏ j ∈ univ \ {i}, w (s j) := prod_pos fun _ _ => hw _
  rw [cost, show total (Function.update s i a) = _ from updated w s i a,
    ← mul_assoc, ← mul_assoc, ← replace] at cmp
  exact le_of_mul_le_mul_right cmp rest

end Inequality.Divisibility.Minors
end
