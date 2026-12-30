import ResidueSizes

noncomputable section
namespace Inequality.Divisibility.Minors
open Adic Set Matrix

/-- Enumerate attained sizes by the number of levels above them.
    This also handles a finite set of sizes and the empty set. -/
private theorem enumerate (S : Set ℝ) (bound : BddAbove S)
    (pos : ∀ x ∈ S, 0 < x) (finite : ∀ x ∈ S, (S ∩ Ici x).Finite) :
    ∃ level : ℕ → ℝ, Antitone level ∧ ∀ x ∈ S, ∃ m, x = level m := by
  let above (x : ℝ) := S ∩ Ici x
  let cut (k : ℕ) := insert (0 : ℝ) {x | x ∈ S ∧ k ≤ (above x).ncard}
  have bounded (k) : BddAbove (cut k) := by
    exact (bound.insert 0).mono (insert_subset_insert fun _ h => h.1)
  refine ⟨fun k => sSup (cut k), ?_, ?_⟩
  · intro a b e
    exact csSup_le_csSup (bounded a) (insert_nonempty _ _) (insert_subset_insert
      (fun _ h => ⟨h.1, e.trans h.2⟩))
  · intro x hx
    refine ⟨(above x).ncard, le_antisymm (le_csSup (bounded _) (Or.inr ⟨hx, le_rfl⟩))
      (csSup_le (insert_nonempty _ _) ?_)⟩
    rintro y (rfl | ⟨hy, rank⟩)
    · exact (pos x hx).le
    · by_contra! lt
      have strict : above y ⊂ above x :=
        ⟨fun _ h => ⟨h.1, le_trans lt.le h.2⟩, fun h => lt.not_ge (mem_Ici.mp (h ⟨hx, mem_Ici.mpr le_rfl⟩).2)⟩
      exact (Set.ncard_lt_ncard strict (finite x hx)).not_ge rank

variable {t : ℕ} {I R : Type} (v : Adic.Place) (φ : I → Vec t →ₗ[ℂ] ℂ)
    [CommRing R] [IsDomain R] [CharZero R] [Ring.HasFiniteQuotients R]
    (ι : R →+* ℂ) (integral : ∀ x, value v (ι x) ≤ 1)

include integral in
theorem discrete_sizes (c : ℝ) (pos : 0 < c)
    (h : ∀ s, ∃ a, value v (select (rows φ) s).det = c * value v (ι a)) :
    Levels v φ := by
  let S := {y | 0 < y ∧ ∃ a, c * value v (ι a) = y}
  have bound : BddAbove S := by
    refine ⟨c, ?_⟩
    rintro _ ⟨_, a, rfl⟩
    exact mul_le_of_le_one_right pos.le (integral a)
  have finite (x : ℝ) (hx : x ∈ S) : (S ∩ Ici x).Finite := by
    have fin := (finite_above v ι integral (div_pos hx.1 pos)).image (c * ·)
    refine fin.subset ?_
    rintro _ ⟨⟨_, a, rfl⟩, le⟩
    exact ⟨_, ⟨(div_le_iff₀' pos).mpr le, a, rfl⟩, rfl⟩
  obtain ⟨level, anti, all⟩ := enumerate S bound (fun _ h => h.1) finite
  refine ⟨level, anti, fun s unit => all _ ⟨norm_pos_iff.mpr
    ((map_ne_zero_iff v.iso v.iso.injective).mpr unit.ne_zero), ?_⟩⟩
  obtain ⟨a, ha⟩ := h s
  exact ⟨a, ha.symm⟩

include integral in
/-- A single denominator for the probe entries suffices. The
    coefficient ring may be the integers of any fixed number field. -/
theorem discrete_rows {d : ℂ} (ne : d ≠ 0)
    (h : ∀ i j, ∃ a, ι a = d * rows φ i j) : Levels v φ := by
  choose f hf using h
  have pos : 0 < value v d := norm_pos_iff.mpr ((map_ne_zero_iff v.iso v.iso.injective).mpr ne)
  refine discrete_sizes v φ ι integral ((value v d ^ t)⁻¹) (by positivity) fun s => ?_
  let M := Matrix.of fun i j => f (s j) i
  have eq : ι.mapMatrix M = d • select (rows φ) s := by
    ext i j
    exact hf (s j) i
  refine ⟨M.det, ?_⟩
  rw [RingHom.map_det, eq, det_smul, Fintype.card_fin, map_mul, map_pow,
    inv_mul_cancel_left₀ (pow_ne_zero _ pos.ne')]

end Inequality.Divisibility.Minors
end
