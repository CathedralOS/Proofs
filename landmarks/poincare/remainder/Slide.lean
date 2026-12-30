import Projected

namespace Poincare.Remainder
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Set
open scoped unitInterval ContinuousMap

-- A homotopy ending inside U gives a homotopy equivalence when its
-- restriction to U stays in U throughout. No pointwise fixing is required.
theorem push {X : Type*} [TopologicalSpace X] (U : Set X)
    (H : C(X, C(I, X))) (start : ∀ x, H x 0 = x) (finish : ∀ x, H x 1 ∈ U)
    (stay : ∀ x ∈ U, ∀ t, H x t ∈ U) : Nonempty (X ≃ₕ U) := by
  let f : C(X, U) := ⟨fun x => ⟨H x 1, finish x⟩,
    (show Continuous (fun x => H x 1) by fun_prop).subtype_mk _⟩
  let g : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨⟨f, g, ContinuousMap.Homotopic.symm ?_, ContinuousMap.Homotopic.symm ?_⟩⟩
  · exact ⟨⟨⟨fun x => H x.2 x.1, by fun_prop⟩, start, fun _ => rfl⟩⟩
  · exact ⟨⟨⟨fun x => ⟨H x.2.val x.1, stay x.2.val x.2.property x.1⟩,
      (show Continuous (fun x : I × U => H x.2.val x.1) by fun_prop).subtype_mk _⟩,
      fun x => Subtype.ext (start x.val), fun _ => rfl⟩⟩

-- Move a band point toward the end opposite s by linear interpolation.
noncomputable def level (s : Bool) (z : Band) (t : I) : ℝ :=
  (1 - t.val) * z.val.2.val + t.val * (SphericalTubeSystem.boundaryLevel (!s)).val

theorem bounds (s : Bool) (z : Band) (t : I) : level s z t ∈ Icc (-1 : ℝ) 1 := by
  have h := z.property
  have h₀ := t.property.1
  have h₁ := t.property.2
  cases s <;> simp [level, SphericalTubeSystem.boundaryLevel] <;>
    constructor <;> nlinarith [h.1, h.2]

noncomputable def slide (s : Bool) (z : Band) (t : I) : Band :=
  ⟨(z.val.1, ⟨level s z t, by
    have h := bounds s z t
    constructor <;> linarith [h.1, h.2]⟩), bounds s z t⟩

theorem slide_cont (s : Bool) : Continuous (fun x : Band × I => slide s x.1 x.2) := by
  unfold slide level
  fun_prop

theorem slide_zero (s : Bool) (z : Band) : slide s z 0 = z := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  simp [slide, level]

theorem fixed (s : Bool) (p : Neck.S2) (t : I) :
    slide s (rim (!s) p) t = rim (!s) p := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  simp [slide, level, rim]
  ring

theorem moved (s : Bool) (z : Band) (t : I) (ht : t ≠ 0) :
    slide s z t ≠ rim s z.val.1 := by
  intro eq
  have coord := congrArg (fun x : Band => x.val.2.val) eq
  have pos : 0 < t.val := lt_of_le_of_ne t.property.1 fun e => ht (Subtype.ext e.symm)
  have h := z.property
  have hi := t.property.2
  cases s <;> simp [slide, level, rim, SphericalTubeSystem.boundaryLevel] at coord <;>
    nlinarith [h.1, h.2]

end Poincare.Remainder
