import Interiors

namespace Poincare.Cylinder
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Set
open scoped Manifold ContDiff
universe u

theorem descend {X Y W : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [TopologicalSpace W] [T2Space W]
    (u : C(X, Y)) (v : C(X, W)) (qu : Topology.IsQuotientMap u)
    (same : ∀ x y, u x = u y ↔ v x = v y) (S : Set W) (image : range v = S) :
    ∃ f : Y ≃ₜ S, ∀ x, (f (u x)).val = v x := by
  let : CompactSpace Y := isCompact_univ_iff.mp
    (show IsCompact (univ : Set Y) by
      rw [← qu.surjective.range_eq]; exact isCompact_range u.continuous)
  have factor : Function.FactorsThrough v u := fun {a b} => (same a b).mp
  let h := qu.lift v factor
  have eq (x) : h (u x) = v x := DFunLike.congr_fun (qu.lift_comp v factor) x
  have inj : Function.Injective h := by
    intro p q
    obtain ⟨a, rfl⟩ := qu.surjective p
    obtain ⟨b, rfl⟩ := qu.surjective q
    rw [eq, eq]
    exact (same a b).mpr
  have ran : range h = S := by
    rw [← image]
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨a, rfl⟩ := qu.surjective q
      exact ⟨a, (eq a).symm⟩
    rintro ⟨a, rfl⟩
    exact ⟨u a, eq a⟩
  have emb := (h.continuous.isClosedEmbedding inj).isEmbedding
  exact ⟨emb.toHomeomorph.trans (Homeomorph.setCongr ran), eq⟩

open ConnectedSumQuotient

theorem sew {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace Model X] [ChartedSpace Model Y] [CompactSpace X] [CompactSpace Y]
    [TopologicalSpace W] [T2Space W]
    (c : BallChart 3 (𝓡 3) X) (d : BallChart 3 (𝓡 3) Y) (t : Neck.S2 ≃ₜ Neck.S2)
    (f : C(c.Punctured, W)) (g : C(d.Punctured, W))
    (hf : Function.Injective f) (hg : Function.Injective g)
    (cross : ∀ p q, inl c d t p = inr c d t q ↔ f p = g q)
    (S : Set W) (cover : range f ∪ range g = S) :
    ∃ H : ConnectedSumQuotient c d t ≃ₜ S,
      (∀ p, (H (inl c d t p)).val = f p) ∧ (∀ q, (H (inr c d t q)).val = g q) := by
  let u : C(c.Punctured ⊕ d.Punctured, ConnectedSumQuotient c d t) :=
    ⟨ConnectedSumQuotient.mk c d t, (isQuotientMap_mk c d t).continuous⟩
  let v : C(c.Punctured ⊕ d.Punctured, W) :=
    ⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩
  have same (p q) : u p = u q ↔ v p = v q := by
    rcases p with p | p <;> rcases q with q | q
    · exact (inl_injective c d t).eq_iff.trans hf.eq_iff.symm
    · exact cross p q
    · exact eq_comm.trans ((cross q p).trans eq_comm)
    exact (inr_injective c d t).eq_iff.trans hg.eq_iff.symm
  have ran : range v = S := by
    rw [← cover]
    ext z
    constructor
    · rintro ⟨p | q, rfl⟩
      · exact Or.inl (mem_range_self p)
      exact Or.inr (mem_range_self q)
    rintro (⟨p, rfl⟩ | ⟨q, rfl⟩)
    · exact ⟨Sum.inl p, rfl⟩
    exact ⟨Sum.inr q, rfl⟩
  obtain ⟨H, eq⟩ := descend u v (isQuotientMap_mk c d t) same S ran
  exact ⟨H, fun p => eq (Sum.inl p), fun q => eq (Sum.inr q)⟩

end Poincare.Cylinder
