import CutsBase

namespace Poincare.Separation
open DifferentialGeometry.Topology Set
open scoped Real
universe u

-- Finite closed cover by an embedded core and disjoint embedded attachments.
theorem glue {A B X Y I : Type*} [Finite I]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace A] [CompactSpace B] [T2Space X]
    (v : C(A, X)) (e : I → C(B, X)) (f : C(A, Y)) (g : I → C(B, Y))
    (hv : Function.Injective v) (he : ∀ i, Function.Injective (e i))
    (disj : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (cover : ∀ x, x ∈ range v ∨ ∃ i, x ∈ range (e i))
    (seam : ∀ i a b, v a = e i b → f a = g i b) :
    ∃ F : C(X, Y), (∀ a, F (v a) = f a) ∧ ∀ i b, F (e i b) = g i b := by
  let T := A ⊕ (Σ _ : I, B)
  let p : C(T, X) := ⟨Sum.elim v (fun z => e z.1 z.2),
    v.continuous.sumElim (continuous_sigma fun i => (e i).continuous)⟩
  let q : C(T, Y) := ⟨Sum.elim f (fun z => g z.1 z.2),
    f.continuous.sumElim (continuous_sigma fun i => (g i).continuous)⟩
  have onto : Function.Surjective p := by
    intro x
    rcases cover x with ⟨a, rfl⟩ | ⟨i, b, rfl⟩
    · exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr ⟨i, b⟩, rfl⟩
  have factor : Function.FactorsThrough q p := by
    rintro (a | ⟨i, b⟩) (a' | ⟨j, b'⟩) h
    · exact congrArg f (hv h)
    · exact seam j a b' h
    · exact (seam i a' b h.symm).symm
    · by_cases hij : i = j
      · subst j
        exact congrArg (g i) (he i h)
      · exact (Set.disjoint_left.mp (disj hij) (mem_range_self b) ⟨b', h.symm⟩).elim
  have quot := p.continuous.isClosedMap.isQuotientMap p.continuous onto
  exact ⟨quot.lift q factor, fun a => DFunLike.congr_fun (quot.lift_comp q factor) (Sum.inl a),
    fun i b => DFunLike.congr_fun (quot.lift_comp q factor) (Sum.inr (⟨i, b⟩ : Σ _ : I, B))⟩

abbrev Tube := Neck.S2 × Set.Icc (-2 : ℝ) 2

noncomputable def turn (z : Tube) : ℝ := 2 * π * max 0 (min 1 z.2.val)

theorem continuous_turn : Continuous turn := by
  unfold turn
  fun_prop

theorem exp_turn {z : Tube} (h : ¬ (-1 < z.2.val ∧ z.2.val < 1)) : Circle.exp (turn z) = 1 := by
  by_cases hl : z.2.val ≤ 0
  · simp [turn, max_eq_left ((min_le_right (1 : ℝ) _).trans hl)]
  · have hr : 1 ≤ z.2.val := by
      by_contra! lt
      exact h ⟨by linarith, lt⟩
    simp [turn, min_eq_left hr]

open Extinction
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

theorem winding (a : E.tubes.Index) :
    ∃ f : C(M.Carrier, Circle), (∀ x : E.tubes.core, f x.val = 1) ∧
      (∀ z, f (E.tubes.tube a z) = Circle.exp (turn z)) ∧
      ∀ b, b ≠ a → ∀ z, f (E.tubes.tube b z) = 1 := by
  classical
  let v : C(E.tubes.core, M.Carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : E.tubes.Index → C(Tube, Circle) := fun b =>
    if b = a then ⟨Circle.exp ∘ turn, Circle.isCoveringMap_exp.continuous.comp continuous_turn⟩
    else ContinuousMap.const _ 1
  let : CompactSpace E.tubes.core := isCompact_iff_compactSpace.mp E.capping.core_compact
  have cover : ∀ x, x ∈ range v ∨ ∃ b, x ∈ range (E.tubes.tube b) := by
    intro x
    by_cases h : x ∈ ⋃ b, E.tubes.removedBand b
    · obtain ⟨b, z, _, hz⟩ := Set.mem_iUnion.mp h
      exact Or.inr ⟨b, z, hz⟩
    · exact Or.inl ⟨⟨x, h⟩, rfl⟩
  have seam (b : E.tubes.Index) (x : E.tubes.core) (z : Tube) (h : v x = E.tubes.tube b z) :
      (1 : Circle) = g b z := by
    by_cases eq : b = a
    · subst b
      simp only [g, ↓reduceIte]
      refine (exp_turn (z := z) ?_).symm
      exact fun hz => x.property (Set.mem_iUnion.mpr ⟨a, z, hz, h.symm⟩)
    · simp [g, eq]
  obtain ⟨f, core, tubes⟩ := glue v E.tubes.tube (ContinuousMap.const _ 1) g
    Subtype.val_injective (fun i => (E.tubes.smooth i).isEmbedding.injective) E.tubes.disjoint cover seam
  exact ⟨f, core, fun z => by simpa [g] using tubes a z,
    fun b h z => by simpa [g, h] using tubes b z⟩

instance tubeConnected : SimplyConnectedSpace Tube := by
  let : ContractibleSpace (Set.Icc (-2 : ℝ) 2) :=
    (convex_Icc _ _).contractibleSpace ⟨0, by constructor <;> norm_num⟩
  exact Neck.band

theorem tube_component (a : E.tubes.Index) (z : Tube) :
    ConnectedComponents.mk (E.tubes.tube a z) = middle E a :=
  congrArg (E.tubes.tube a).continuous.connectedComponentsMap
    (Subsingleton.elim (ConnectedComponents.mk z) (ConnectedComponents.mk midpoint))

theorem lifted (a : E.tubes.Index) (h : Trivial (M.component (middle E a)).Carrier) :
    ∃ l : C(M.Carrier, ℝ), (∀ x : E.tubes.core, Circle.exp (l x.val) = 1) ∧
      (∀ z, l (E.tubes.tube a z) = turn z) ∧
      ∀ b, b ≠ a → ∀ z w, l (E.tubes.tube b z) = l (E.tubes.tube b w) := by
  classical
  obtain ⟨f, core, along, other⟩ := winding E a
  let U := M.componentSet (middle E a)
  let X := (M.component (middle E a)).Carrier
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Model X
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let f' : C(X, Circle) := ⟨f ∘ Subtype.val, f.continuous.comp continuous_subtype_val⟩
  let x₀ : X := ⟨E.tubes.tube a midpoint, rfl⟩
  have start : Circle.exp (turn midpoint) = f' x₀ := (along midpoint).symm
  have := h x₀
  obtain ⟨p, ⟨init, eq⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_range_le
    (f := f') (a₀ := x₀) start (by
      rintro _ ⟨γ, rfl⟩
      rw [Subsingleton.elim γ 1, map_one]
      exact Subgroup.one_mem _)
  let l : M.Carrier → ℝ := fun x => if hx : x ∈ U then p ⟨x, hx⟩ else 0
  have onU (x : U) : l x.val = p x := by
    simp [l, x.property]
    rfl
  have inside : ContinuousOn l U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact p.continuous.congr (fun x => (onU x).symm)
  have outside : ContinuousOn l Uᶜ :=
    (show ContinuousOn (fun _ => (0 : ℝ)) Uᶜ from continuousOn_const).congr (fun x hx => by simp [l, show x ∉ U from hx])
  have cont : Continuous l := by
    simpa only [Set.union_compl_self, continuousOn_univ] using
      inside.union_of_isOpen outside (M.isOpen_componentSet _) (M.isClosed_componentSet _).isOpen_compl
  have lifts (x) : Circle.exp (l x) = f x := by
    by_cases hx : x ∈ U
    · exact (congrArg Circle.exp (onU ⟨x, hx⟩)).trans (congrFun eq ⟨x, hx⟩)
    · have out : l x = 0 := by simp [l, hx]
      rw [out, Circle.exp_zero]
      by_cases hx' : x ∈ ⋃ b, E.tubes.removedBand b
      · obtain ⟨b, z, _, rfl⟩ := Set.mem_iUnion.mp hx'
        exact (other b (fun e => hx (e ▸ tube_component E a z)) z).symm
      · exact (core ⟨x, hx'⟩).symm
  refine ⟨⟨l, cont⟩, fun x => (lifts x.val).trans (core x), ?_, ?_⟩
  · exact congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
      (cont.comp (E.tubes.tube a).continuous) continuous_turn
      (funext fun z => (lifts _).trans (along z)) midpoint ((onU x₀).trans init))
  · intro b ne
    exact Circle.isCoveringMap_exp.const_of_comp (cont.comp (E.tubes.tube b).continuous)
      (fun z w => ((lifts _).trans (other b ne z)).trans ((lifts _).trans (other b ne w)).symm)

end Poincare.Separation
