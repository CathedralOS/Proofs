namespace ConstructionControls
open Construction New Estimate

/-- Adjacent closed windows can meet when the step equals the width. -/
theorem needGap :
    ¬ ∀ d w i j p q : ℝ, 0 < w → w ≤ d → i + 1 ≤ j →
      p ≤ d * i + w → d * j ≤ q → p < q := by
  intro h
  exact lt_irrefl (1 : ℝ) (h 1 1 0 1 1 1 (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num))

/-- A witness for a different projection cannot discharge the joint condition. -/
theorem needSupport (P : Parameters) : ¬ Existence (fun _ _ => False) := by
  intro h
  obtain ⟨_, _, impossible, _⟩ := (h P (ε := 1 / 200) (by norm_num) (by norm_num)).exists
  exact impossible

end ConstructionControls
