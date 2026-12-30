namespace Poincare.Neck
open Set DifferentialGeometry.Topology
open FundamentalGroup (fundamentalGroupMulEquivOfPathConnected)
universe u

-- A connected overlap prevents an open piece of the cover from splitting.
theorem connected_piece {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {U V : Set X} (hu : IsOpen U) (hv : IsOpen V) (cover : U ∪ V = univ)
    (inter : IsConnected (U ∩ V)) : IsConnected U := by
  obtain ⟨p, hp, hp'⟩ := inter.nonempty
  refine ⟨⟨p, hp⟩, ?_⟩
  intro A B ha hb h ab bb
  have hit : ∀ C D : Set X, IsOpen C → IsOpen D → U ⊆ C ∪ D →
      (U ∩ D).Nonempty → p ∈ C → (U ∩ (C ∩ D)).Nonempty := by
    intro C D hc hd sub d pc
    have hcov : univ ⊆ (C ∩ U ∪ V) ∪ (D ∩ U) := by
      rw [← cover]
      grind
    obtain ⟨z, zu, zd⟩ := d
    obtain ⟨q, _, hq, qd, qu⟩ := isPreconnected_univ _ _ ((hc.inter hu).union hv)
      (hd.inter hu) hcov ⟨p, trivial, .inr hp'⟩ ⟨z, trivial, zd, zu⟩
    rcases hq with hq | qv
    · exact ⟨q, qu, hq.1, qd⟩
    obtain ⟨r, hr, both⟩ := inter.isPreconnected _ _ hc hd (inter_subset_left.trans sub)
      ⟨p, ⟨hp, hp'⟩, pc⟩ ⟨q, ⟨qu, qv⟩, qd⟩
    exact ⟨r, hr.1, both⟩
  rcases h hp with pc | pd
  · exact hit A B ha hb h bb pc
  · rw [inter_comm A B]
    exact hit B A hb ha (by rwa [union_comm]) ab pd

noncomputable def boolCoprod (G : Bool → Type u) [∀ i, Group (G i)] :
    Monoid.CoprodI G ≃* Monoid.Coprod (G false) (G true) :=
  MonoidHom.toMulEquiv
    (Monoid.CoprodI.lift fun | false => Monoid.Coprod.inl | true => Monoid.Coprod.inr)
    (Monoid.Coprod.lift (Monoid.CoprodI.of (M := G) (i := false))
      (Monoid.CoprodI.of (M := G) (i := true)))
    (by
      apply Monoid.CoprodI.ext_hom
      intro i
      cases i <;> ext g <;> simp [Monoid.CoprodI.lift_of])
    (by apply Monoid.Coprod.hom_ext <;> ext g <;> simp [Monoid.CoprodI.lift_of])

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

noncomputable def move [PathConnectedSpace Y] (e : X ≃ₜ Y) (x : X) (y : Y) :
    FundamentalGroup X x ≃* FundamentalGroup Y y :=
  (fundamentalGroupMulEquivOfHomotopyEquiv e.toHomotopyEquiv x (e x) rfl).trans
    (fundamentalGroupMulEquivOfPathConnected (e x) y)

theorem split [PathConnectedSpace X] {U V : Set X}
    (hu : IsOpen U) (hv : IsOpen V) (cover : U ∪ V = univ)
    (inter : IsSimplyConnected (U ∩ V)) [PathConnectedSpace U] [PathConnectedSpace V]
    (x : X) (u : U) (v : V) :
    Nonempty (FundamentalGroup X x ≃* Monoid.Coprod (FundamentalGroup U u) (FundamentalGroup V v)) := by
  have := inter.simplyConnectedSpace
  obtain ⟨p, hp⟩ := inter.nonempty
  let base := fundamentalGroupMulEquivOfPathConnected x p
  let eqv := VanKampen.fundamentalGroupEquivFreeProduct U V hu hv cover p hp
  let regroup := boolCoprod (VanKampen.fundamentalGroupFactor U V p hp)
  let left := fundamentalGroupMulEquivOfPathConnected (⟨p, hp.1⟩ : U) u
  let right := fundamentalGroupMulEquivOfPathConnected (⟨p, hp.2⟩ : V) v
  exact ⟨((base.trans eqv.symm).trans regroup).trans (left.coprodCongr right)⟩

theorem adjoin [PathConnectedSpace X] {U V : Set X}
    (hu : IsOpen U) (hv : IsOpen V) (cover : U ∪ V = univ)
    (inter : IsSimplyConnected (U ∩ V)) [PathConnectedSpace U] (h : IsSimplyConnected V)
    (x : X) (u : U) : Nonempty (FundamentalGroup X x ≃* FundamentalGroup U u) := by
  have := h.simplyConnectedSpace
  let v : V := Classical.arbitrary _
  obtain ⟨e⟩ := split hu hv cover inter x u v
  let : Unique (FundamentalGroup V v) := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
  let trivialGroup : FundamentalGroup V v ≃* PUnit.{1} := MulEquiv.ofUnique
  exact ⟨(e.trans ((MulEquiv.refl _).coprodCongr trivialGroup)).trans (MulEquiv.coprodPUnit _)⟩

theorem bridge {A B D : Set X}
    (ha : IsOpen A) (hb : IsOpen B) (hd : IsOpen D) (cover : A ∪ D ∪ B = univ)
    (sep : Disjoint A B) [PathConnectedSpace A] [PathConnectedSpace B]
    (neck : IsSimplyConnected D) (left : IsSimplyConnected (A ∩ D))
    (right : IsSimplyConnected (D ∩ B)) (x : X) (a : A) (b : B) :
    Nonempty (FundamentalGroup X x ≃* Monoid.Coprod (FundamentalGroup A a) (FundamentalGroup B b)) := by
  let W := A ∪ D
  have : PathConnectedSpace W := isPathConnected_iff_pathConnectedSpace.mp
    ((isPathConnected_iff_pathConnectedSpace.mpr (inferInstance : PathConnectedSpace A)).union
      neck.isPathConnected left.nonempty)
  let w := Classical.arbitrary (↥W)
  have meet : W ∩ B = D ∩ B := by rw [union_inter_distrib_right, sep.inter_eq, empty_union]
  have : PathConnectedSpace X := by
    rw [pathConnectedSpace_iff_univ, ← cover]
    apply IsPathConnected.union
    · exact isPathConnected_iff_pathConnectedSpace.mpr (inferInstance : PathConnectedSpace W)
    · exact isPathConnected_iff_pathConnectedSpace.mpr (inferInstance : PathConnectedSpace B)
    · exact meet.symm ▸ right.nonempty
  obtain ⟨e⟩ := split (ha.union hd) hb cover (meet.symm ▸ right) x w b
  let i := (Subtype.val : W → X)
  have aux : ∀ T : Set X, T ⊆ W → T ⊆ range i := fun T h x hx => ⟨⟨x, h hx⟩, rfl⟩
  let f : (i ⁻¹' A) ≃ₜ A :=
    Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (aux _ subset_union_left)
  have : PathConnectedSpace (i ⁻¹' A) := f.symm.pathConnectedSpace
  have pull (T : Set X) (h : T ⊆ W) (ht : IsSimplyConnected T) : IsSimplyConnected (i ⁻¹' T) :=
    (Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (aux T h)).toHomotopyEquiv
      |>.simplyConnectedSpace_iff.mpr ht
  have cov : (i ⁻¹' A) ∪ (i ⁻¹' D) = univ := eq_univ_of_forall fun t => t.2
  obtain ⟨k⟩ := adjoin (ha.preimage continuous_subtype_val) (hd.preimage continuous_subtype_val)
    cov (pull _ (inter_subset_left.trans subset_union_left) left)
    (pull _ subset_union_right neck) w (f.symm a)
  exact ⟨e.trans ((k.trans (move f _ a)).coprodCongr (MulEquiv.refl _))⟩

end Poincare.Neck
