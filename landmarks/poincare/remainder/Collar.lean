import Slide

namespace Poincare.Remainder
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Set
open scoped unitInterval ContinuousMap
universe u

theorem slide_one (s : Bool) (z : Band) : slide s z 1 = rim (!s) z.val.1 := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  simp [slide, level, rim]

-- The band attaches to B at the far end. Its other end meets the
-- excluded base A. Pushing to the far end works on the closed half,
-- on its open part away from A, and on B itself.
theorem close_side {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
    (a : E.tubes.Index) (s : Bool) (A B : Set M.Carrier)
    (closed : IsClosed B) (apart : Disjoint A B)
    (near : ∀ z, band E a z ∈ A → z = rim s z.val.1)
    (far : ∀ z, band E a z ∈ B → z = rim (!s) z.val.1)
    (attached : ∀ p, band E a (rim (!s) p) ∈ B)
    (simple : IsSimplyConnected ((B ∪ range (band E a)) \ A)) :
    IsSimplyConnected (B ∪ range (band E a)) ∧ IsSimplyConnected B := by
  let X := B ∪ range (band E a)
  let : CompactSpace B := isCompact_iff_compactSpace.mp closed.isCompact
  let i : C(B, X) := ⟨fun y => ⟨y.val, Or.inl y.property⟩, continuous_subtype_val.subtype_mk _⟩
  let j : C(Band, X) := ⟨fun z => ⟨band E a z, Or.inr (Set.mem_range_self z)⟩,
    (band E a).continuous.subtype_mk _⟩
  let f : C(B, C(I, X)) := ContinuousMap.curry ⟨fun p => i p.1, i.continuous.comp continuous_fst⟩
  let g : C(Band, C(I, X)) :=
    ContinuousMap.curry ⟨fun p => j (slide s p.1 p.2), j.continuous.comp (slide_cont s)⟩
  have hi : Function.Injective i := fun _ _ e => Subtype.ext (congrArg (fun x : X => x.val) e)
  have hj : Function.Injective j := fun _ _ e =>
    Subtype.ext ((E.tubes.smooth a).isEmbedding.injective (congrArg (fun x : X => x.val) e))
  have cover (x : X) : x ∈ range i ∨ ∃ _ : Unit, x ∈ range j := by
    rcases x.property with hx | ⟨z, hz⟩
    · exact Or.inl ⟨⟨x.val, hx⟩, rfl⟩
    · exact Or.inr ⟨(), z, Subtype.ext hz⟩
  have agree (y : B) (z : Band) (eq : i y = j z) : f y = g z := by
    have same : y.val = band E a z := congrArg (fun x : X => x.val) eq
    have h : band E a z ∈ B := same ▸ y.property
    apply ContinuousMap.ext
    intro t
    change i y = j (slide s z t)
    rw [eq, far z h, fixed]
  obtain ⟨H, base, cylinder⟩ := glue i (fun _ : Unit => j) f (fun _ => g)
    hi (fun _ => hj) (fun _ _ ne => (ne (Subsingleton.elim _ _)).elim) cover (fun _ => agree)
  have zero (x) : H x 0 = x := by
    rcases cover x with ⟨y, rfl⟩ | ⟨_, z, rfl⟩
    · rw [base]; rfl
    · rw [cylinder ()]
      exact congrArg j (slide_zero s z)
  have enters (x) (t : I) (ht : t ≠ 0) : (H x t).val ∉ A := by
    rcases cover x with ⟨y, rfl⟩ | ⟨_, z, rfl⟩
    · rw [base]
      exact fun h => Set.disjoint_left.mp apart h y.property
    · rw [cylinder ()]
      exact fun h => moved s z t ht (near (slide s z t) h)
  have emb := Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ X)
  let U : Set X := Subtype.val ⁻¹' Aᶜ
  have hu : IsSimplyConnected U := by
    rw [← emb.isSimplyConnected_image]
    convert simple using 1
    ext x
    simp [X, U]
  obtain ⟨e⟩ := push U H zero (fun x => enters x 1 one_ne_zero) (by
    intro x hx t
    by_cases ht : t = 0
    · rwa [ht, zero]
    · exact enters x t ht)
  have full : SimplyConnectedSpace X := e.simplyConnectedSpace (hY := hu)
  refine ⟨full, ?_⟩
  let D : Set X := Subtype.val ⁻¹' B
  have hb (x : X) (hx : x ∈ D) (t : I) : H x t ∈ D := by
    have eq : x = i ⟨x.val, hx⟩ := rfl
    rw [eq, base]
    exact hx
  obtain ⟨r⟩ := push D H zero (by
    intro x
    rcases cover x with ⟨y, rfl⟩ | ⟨_, z, rfl⟩
    · rw [base]
      exact y.property
    · rw [cylinder ()]
      change band E a (slide s z 1) ∈ B
      rw [slide_one]
      exact attached _) hb
  have im : (Subtype.val : X → M.Carrier) '' D = B :=
    image_preimage_eq_of_subset (fun x hx => ⟨⟨x, Or.inl hx⟩, rfl⟩)
  exact im ▸ (emb.isSimplyConnected_image (s := D)).mpr r.symm.simplyConnectedSpace

end Poincare.Remainder
