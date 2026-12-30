import Radial

namespace Poincare.Recap
open DifferentialGeometry.Topology Set
open scoped unitInterval

-- A closed 3-ball meets the compact base precisely along its boundary.
structure Filling (Y : Type*) [TopologicalSpace Y] where
  base : Set Y
  compact : IsCompact base
  cap : C(Ball, Y)
  emb : Topology.IsEmbedding cap
  cover : ∀ y, y ∈ base ∨ y ∈ range cap
  seam : ∀ z, cap z ∈ base ↔ ‖z.val‖ = 1

namespace Filling
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] (F : Filling Y)

noncomputable def exterior := (F.cap '' outsideᶜ)ᶜ

theorem exterior_open : IsOpen F.exterior :=
  (((isOpen_lt continuous_const continuous_subtype_val.norm).isClosed_compl.isCompact.image
    F.cap.continuous).isClosed).isOpen_compl

omit [T2Space Y] in
theorem mem (z) : F.cap z ∈ F.exterior ↔ z ∈ outside := by
  constructor
  · exact fun h => by_contra fun hz => h ⟨z, hz, rfl⟩
  · rintro h ⟨w, hw, eq⟩
    exact hw ((F.emb.injective eq).symm ▸ h)

omit [T2Space Y] in
theorem sub : F.base ⊆ F.exterior := by
  intro x hx
  rintro ⟨z, hz, rfl⟩
  exact hz (show 1 / 2 < ‖z.val‖ by rw [(F.seam z).mp hx]; norm_num)

omit [T2Space Y] in
theorem cavity : F.baseᶜ = F.cap '' inside := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, rfl⟩ := (F.cover x).resolve_left hx
    exact ⟨z, lt_of_le_of_ne z.property (fun e => hx ((F.seam z).mpr e)), rfl⟩
  · rintro ⟨z, hz, rfl⟩ mem
    exact (ne_of_lt hz) ((F.seam z).mp mem)

theorem deform :
    ∃ H : C(Y, C(I, Y)), (∀ x ∈ F.base, ∀ t, H x t = x) ∧
      ∀ z t, H (F.cap z) t = F.cap (expand z t) := by
  let : CompactSpace F.base := isCompact_iff_compactSpace.mp F.compact
  let i : C(F.base, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(F.base, C(I, Y)) :=
    ContinuousMap.curry ⟨fun p => i p.1, i.continuous.comp continuous_fst⟩
  let g : C(Ball, C(I, Y)) :=
    ContinuousMap.curry ⟨fun p => F.cap (expand p.1 p.2), F.cap.continuous.comp continuous_expand⟩
  have agree (y : F.base) (z) (e : i y = F.cap z) : f y = g z := by
    have h : i y ∈ F.base := y.property
    apply ContinuousMap.ext
    intro t
    change i y = F.cap (expand z t)
    rw [e, fixed z ((F.seam z).mp (e ▸ h))]
  obtain ⟨H, b, c⟩ := Separation.glue i (fun _ : Unit => F.cap) f (fun _ => g)
    Subtype.val_injective (fun _ => F.emb.injective)
    (fun _ _ ne => (ne (Subsingleton.elim _ _)).elim)
    (fun x => (F.cover x).imp (fun h => ⟨⟨x, h⟩, rfl⟩) (fun h => ⟨(), h⟩)) (fun _ => agree)
  exact ⟨H, fun x hx t => DFunLike.congr_fun (b ⟨x, hx⟩) t,
    fun z t => DFunLike.congr_fun (c () z) t⟩

theorem exterior_simple (h : IsSimplyConnected F.base) : IsSimplyConnected F.exterior := by
  obtain ⟨H, b, c⟩ := F.deform
  have stay (x : F.exterior) (t : I) : H x.val t ∈ F.exterior := by
    rcases F.cover x.val with hx | ⟨z, eq⟩
    · rw [b _ hx]
      exact x.property
    have hz := (F.mem z).mp (eq.symm ▸ x.property)
    rw [← eq, c, mem]
    exact lt_of_lt_of_le (show 1 / 2 < ‖z.val‖ from hz) (scale_bounds z t).1
  let G : C(F.exterior, C(I, F.exterior)) := ContinuousMap.curry
    ⟨fun p => ⟨H p.1.val p.2, stay p.1 p.2⟩,
      (show Continuous (fun p : F.exterior × I => H p.1.val p.2) by fun_prop).subtype_mk _⟩
  let A : Set F.exterior := Subtype.val ⁻¹' F.base
  have ha : IsSimplyConnected A := by
    rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image]
    have sub : F.base ⊆ range (Subtype.val : F.exterior → Y) := fun x hx => ⟨⟨x, F.sub hx⟩, rfl⟩
    rwa [show A = _ from rfl, Set.image_preimage_eq_of_subset sub]
  obtain ⟨e⟩ := Remainder.push A G (by
    intro x
    apply Subtype.ext
    change H x.val 0 = x.val
    rcases F.cover x.val with hx | ⟨z, eq⟩
    · exact b x.val hx 0
    · rw [← eq, c, expand_zero]) (by
    intro x
    change H x.val 1 ∈ F.base
    rcases F.cover x.val with hx | ⟨z, eq⟩
    · rwa [b _ hx]
    · have hz := (F.mem z).mp (eq.symm ▸ x.property)
      rw [← eq, c, seam]
      exact expand_one z hz) (by
    intro x hx t
    change H x.val t ∈ F.base
    rw [b _ hx]
    exact hx)
  exact e.simplyConnectedSpace (hY := ha)

theorem simple (h : IsSimplyConnected F.base) : SimplyConnectedSpace Y := by
  have u := F.exterior_simple h
  have v : IsSimplyConnected F.baseᶜ := F.cavity.symm ▸ F.emb.isSimplyConnected_image.mpr simple_inside
  have meet : IsSimplyConnected (F.exterior ∩ F.baseᶜ) := by
    rw [cavity]
    have eq : F.exterior ∩ F.cap '' inside = F.cap '' (outside ∩ inside) := by
      ext x
      constructor
      · rintro ⟨hx, z, hz, rfl⟩
        exact ⟨z, ⟨(F.mem z).mp hx, hz⟩, rfl⟩
      · rintro ⟨z, ⟨hz, he⟩, rfl⟩
        exact ⟨(F.mem z).mpr hz, z, he, rfl⟩
    rw [eq]
    exact F.emb.isSimplyConnected_image.mpr simple_annulus
  have cover : F.exterior ∪ F.baseᶜ = univ :=
    eq_univ_of_forall fun x => (em (x ∈ F.base)).imp (fun h => F.sub h) id
  let : PathConnectedSpace Y := pathConnectedSpace_iff_univ.mpr
    (cover ▸ u.isPathConnected.union v.isPathConnected meet.nonempty)
  have hu := u.simplyConnectedSpace
  obtain ⟨x, hx, _⟩ := meet.nonempty
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, ?_⟩
  intro y γ
  obtain ⟨e⟩ := Neck.adjoin F.exterior_open F.compact.isClosed.isOpen_compl cover meet v y ⟨x, hx⟩
  have sub := e.subsingleton
  rw [← Path.Homotopic.Quotient.eq]
  exact congrArg FundamentalGroup.toPath
    (sub.elim (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl y))))

end Filling
end Poincare.Recap
