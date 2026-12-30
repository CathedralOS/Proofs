import FreezeRows

noncomputable section
namespace Inequality.Divisibility.Minors
open Adic Matrix Finset

variable {n : ℕ} {J : Type} [Finite J] (v : Adic.Place)
    (y : J → Vec n) (w : J → ℝ)

def score (s : Fin n → J) (i : Fin n) (a : J) : ℝ :=
  value v (select y (Function.update s i a)).det / w a

private theorem best (s : Fin n → J) (i : Fin n) :
    ∃ a, ∀ b, score v y w s i b ≤ score v y w s i a := by
  classical
  let _ := Fintype.ofFinite J
  obtain ⟨a, _, h⟩ := exists_max_image univ (score v y w s i) ⟨s i, mem_univ _⟩
  exact ⟨a, fun b => h b (mem_univ _)⟩

def step (s : Fin n → J) (i : Fin n) : Fin n → J :=
  Function.update s i (best v y w s i).choose

variable {v y w}
theorem settleColumn (hw : ∀ a, 0 < w a) {s : Fin n → J}
    (pos : 0 < value v (select y s).det) (i : Fin n) :
    0 < value v (select y (step v y w s i)).det ∧
      ∀ j, (j = i ∨ Settled v y w s j) → Settled v y w (step v y w s i) j := by
  let a := (best v y w s i).choose
  have h := (best v y w s i).choose_spec
  have old : 0 < score v y w s i (s i) := by
    simpa [score] using div_pos pos (hw (s i))
  have next : 0 < value v (select y (step v y w s i)).det :=
    (div_pos_iff_of_pos_right (hw a)).mp (old.trans_le (h (s i)))
  have chosen : Settled v y w (step v y w s i) i := by
    refine (settled_iff next).mpr fun b => ?_
    rw [replace]
    unfold step
    rw [Function.update_idem, Function.update_self]
    exact (div_le_div_iff₀ (hw b) (hw a)).mp (h b)
  refine ⟨next, fun j hj => ?_⟩
  by_cases e : j = i
  · exact e.symm ▸ chosen
  exact (hj.resolve_left e).preserve hw pos e a next chosen

theorem sweep (hw : ∀ a, 0 < w a) (order : List (Fin n)) (s : Fin n → J)
    (pos : 0 < value v (select y s).det) :
    0 < value v (select y (order.foldl (step v y w) s)).det ∧
      ∀ j, (j ∈ order ∨ Settled v y w s j) →
        Settled v y w (order.foldl (step v y w) s) j := by
  induction order generalizing s with
  | nil => exact ⟨pos, fun _ h => h.resolve_left (List.not_mem_nil)⟩
  | cons i tail ih =>
    have next := settleColumn hw pos i
    have rest := ih _ next.1
    refine ⟨rest.1, fun j hj => rest.2 j ?_⟩
    rw [List.mem_cons] at hj
    by_cases h : j ∈ tail
    · exact Or.inl h
    exact Or.inr (next.2 j (hj.imp_left (fun e => e.resolve_right h)))

/-- Process every column once. Any order and any ties are allowed. -/
theorem pivot_of_cover (hw : ∀ a, 0 < w a) (order : List (Fin n)) (cover : ∀ i, i ∈ order)
    (s : Fin n → J) (pos : 0 < value v (select y s).det) :
    Pivot v y w (order.foldl (step v y w) s) := by
  obtain ⟨positive, rows⟩ := sweep hw order s pos
  exact ⟨positive, fun i => (settled_iff positive).mp (rows i (Or.inl (cover i)))⟩

end Inequality.Divisibility.Minors
end
