import Active

namespace Poincare.Interiors
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Poincare.Embedding Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

-- Both sides have the same open complement when their closed
-- replacements meet the common base along the same seam.
theorem complements {X : Type*} {S T R L C B : Set X}
    (source : S = L ∪ R ∪ C) (target : T = R ∪ B)
    (apart : Disjoint L R) (seam : C ∩ R = B ∩ R) :
    S \ (L ∪ C) = T \ B := by
  rw [source, target]
  ext p
  constructor
  · rintro ⟨h, miss⟩
    have r : p ∈ R := by
      rcases h with (l | r) | c
      · exact (miss (Or.inl l)).elim
      · exact r
      exact (miss (Or.inr c)).elim
    refine ⟨Or.inl r, fun b => ?_⟩
    exact miss (Or.inr (((Set.ext_iff.mp seam p).mpr ⟨b, r⟩).1))
  rintro ⟨h, miss⟩
  have r : p ∈ R := h.resolve_right miss
  refine ⟨Or.inl (Or.inr r), ?_⟩
  rintro (l | c)
  · exact Set.disjoint_left.mp apart l r
  exact miss (((Set.ext_iff.mp seam p).mp ⟨c, r⟩).1)

noncomputable def delete (x : State E) (A : Set (Ambient E)) (hA : IsCompact A) :
    TopologicalSpace.Opens (stage E x) :=
  ⟨Subtype.val ⁻¹' Aᶜ, hA.isClosed.isOpen_compl.preimage continuous_subtype_val⟩

theorem restrict (x y : State E) (hx : Good E x) (hy : Good E y)
    {A B : Set (Ambient E)} (hA : IsCompact A) (hB : IsCompact B)
    (eq : stage E x \ A = stage E y \ B)
    (same : ∀ p ∈ stage E x \ A, p ∈ bands E x.1 ↔ p ∈ bands E y.1) :
    let _ := Patches.atlas E x hx
    let _ := Patches.atlas E y hy
    ∃ f : delete E x A hA ≃ₘ⟮𝓡 3, 𝓡 3⟯ delete E y B hB, ∀ p, (f p).val.val = p.val.val := by
  let _ := Patches.atlas E x hx
  let _ := Patches.atlas E y hy
  let U := delete E x A hA
  let V := delete E y B hB
  have fwd (p : U) : p.val.val ∈ stage E y \ B :=
    (Set.ext_iff.mp eq _).mp ⟨p.val.property, p.property⟩
  have back (p : V) : p.val.val ∈ stage E x \ A :=
    (Set.ext_iff.mp eq _).mpr ⟨p.val.property, p.property⟩
  let f : U ≃ V :=
    ⟨fun p => ⟨⟨_, (fwd p).1⟩, (fwd p).2⟩, fun p => ⟨⟨_, (back p).1⟩, (back p).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have left := shared E x y hx hy U V f (fun _ => rfl) (fun p =>
    aligned E x y hx hy p.val.property (fwd p).1 (same _ ⟨p.val.property, p.property⟩))
  have right := shared E y x hy hx V U f.symm (fun _ => rfl) (fun p =>
    aligned E y x hy hx p.val.property (back p).1 (same _ (back p)).symm)
  exact ⟨⟨f, left, right⟩, fun _ => rfl⟩

end Poincare.Interiors
