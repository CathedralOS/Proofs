import Interiors

namespace Poincare.Cylinder
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Set
open scoped Manifold ContDiff
universe u

-- Replace one compact piece while keeping the other piece fixed.
-- Both intersection conditions are needed for injectivity.
theorem substitute {X Y W : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace W]
    {u : X → W} (hu : Topology.IsEmbedding u)
    {A : Set W} (hA : IsCompact A)
    (p q : C(Y, W)) (hp : Function.Injective p) (hq : Function.Injective q)
    (cover : range u = A ∪ range p)
    (keep : ∀ z, p z ∈ A → p z = q z) (back : ∀ z, q z ∈ A → p z = q z) :
    ∃ f : C(X, W), Function.Injective f ∧ range f = A ∪ range q ∧
      (∀ x, u x ∈ A → f x = u x) ∧ (∀ x z, u x = p z → f x = q z) := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let v := Sum.elim (Subtype.val : A → W) p
  let w := Sum.elim (Subtype.val : A → W) q
  have pre (a) : ∃ x, u x = v a := by
    change v a ∈ range u
    rw [cover]
    cases a with
    | inl x => exact Or.inl x.property
    | inr z => exact Or.inr (mem_range_self z)
  choose t ht using pre
  have cv : Continuous t := by
    apply hu.continuous_iff.mpr
    rw [show u ∘ t = v from funext ht]
    exact continuous_subtype_val.sumElim p.continuous
  have cw : Continuous w := continuous_subtype_val.sumElim q.continuous
  have onto : Function.Surjective t := by
    intro x
    rcases (Set.ext_iff.mp cover _).mp (mem_range_self x) with h | ⟨z, hz⟩
    · exact ⟨Sum.inl ⟨_, h⟩, hu.injective (ht _)⟩
    exact ⟨Sum.inr z, hu.injective ((ht _).trans hz)⟩
  have same (a b) : t a = t b ↔ w a = w b := by
    rw [← hu.injective.eq_iff, ht, ht]
    rcases a with x | z <;> rcases b with y | r
    · rfl
    · change x.val = p r ↔ x.val = q r
      exact ⟨fun h => h.trans (keep _ (h ▸ x.property)),
        fun h => h.trans (back _ (h ▸ x.property)).symm⟩
    · change p z = y.val ↔ q z = y.val
      exact ⟨fun h => (keep _ (h.symm ▸ y.property)).symm.trans h,
        fun h => (back _ (h.symm ▸ y.property)).trans h⟩
    · exact hp.eq_iff.trans hq.eq_iff.symm
  let tc : C(A ⊕ Y, X) := ⟨t, cv⟩
  have qt : Topology.IsQuotientMap tc := cv.isClosedMap.isQuotientMap cv onto
  have factor : Function.FactorsThrough w t := fun {a b} => (same a b).mp
  let m : C(A ⊕ Y, W) := ⟨w, cw⟩
  let f := qt.lift m factor
  have eq (a) : f (t a) = w a := DFunLike.congr_fun (qt.lift_comp m factor) a
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨a, rfl⟩ := onto x
    obtain ⟨b, rfl⟩ := onto y
    rw [eq, eq]
    exact (same _ _).mpr
  · ext x
    constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨a, rfl⟩ := onto p
      rw [eq]
      cases a with
      | inl y => exact Or.inl y.property
      | inr z => exact Or.inr (mem_range_self z)
    rintro (h | ⟨z, rfl⟩)
    · exact ⟨_, eq (Sum.inl ⟨x, h⟩)⟩
    exact ⟨_, eq (Sum.inr z)⟩
  · intro x h
    let a : A ⊕ Y := Sum.inl ⟨u x, h⟩
    exact (congrArg f (hu.injective (ht a) : t a = x)).symm.trans (eq a)
  intro x z h
  exact (congrArg f (hu.injective (h.trans (ht (Sum.inr z)).symm))).trans (eq _)

end Poincare.Cylinder
