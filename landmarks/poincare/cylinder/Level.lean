import Interiors

namespace Poincare.Cylinder
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Set
open scoped Manifold ContDiff
universe u

-- The radial parameter runs from 1/4 (the glued sphere) to 1
-- (the attaching port). The signed height runs from 0 to ±1.
noncomputable def level (s : Bool) (r : Radius) : ℝ :=
  if s then (4 * r.val - 1) / 3 else -(4 * r.val - 1) / 3

theorem level_bounds (s : Bool) (r : Radius) : level s r ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨lo, hi⟩ := r.property
  cases s <;> simp only [level, Bool.false_eq_true, ↓reduceIte, mem_Icc] <;>
    constructor <;> linarith

theorem level_inj (s : Bool) : Function.Injective (level s) := by
  intro r t h
  apply Subtype.ext
  cases s <;> simp [level] at h <;> linarith

theorem opposite (s : Bool) (r t : Radius) :
    level s r = level (!s) t ↔ r = Interiors.inner ∧ t = Interiors.inner := by
  constructor
  · intro h
    have lo := r.property.1
    have hi := t.property.1
    suffices r.val = 1/4 ∧ t.val = 1/4 from ⟨Subtype.ext this.1, Subtype.ext this.2⟩
    cases s <;> simp [level] at h <;> constructor <;> linarith
  rintro ⟨rfl, rfl⟩
  cases s <;> norm_num [level, Interiors.inner]

theorem cover_level (s : Bool) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    t ∈ range (level s) ∨ t ∈ range (level (!s)) := by
  have pos : 0 ≤ t → t ∈ range (level true) := by
    intro h
    refine ⟨⟨(3 * t + 1) / 4, by constructor <;> linarith [ht.2]⟩, ?_⟩
    simp [level]; ring
  have neg : t ≤ 0 → t ∈ range (level false) := by
    intro h
    refine ⟨⟨(1 - 3 * t) / 4, by constructor <;> linarith [ht.1]⟩, ?_⟩
    simp [level]; ring
  cases s
  · exact (le_total t 0).imp neg pos
  exact (le_total 0 t).imp pos neg

noncomputable def position (s : Bool) : C(Radius, Icc (-2 : ℝ) 2) :=
  ⟨fun r => ⟨level s r, Icc_subset_Icc (by norm_num) (by norm_num) (level_bounds s r)⟩,
    Continuous.subtype_mk (show Continuous (level s) by unfold level; cases s <;> simp <;> fun_prop) (fun r => Icc_subset_Icc (by norm_num) (by norm_num) (level_bounds s r))⟩

end Poincare.Cylinder
