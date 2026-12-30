import Projected

namespace Poincare.Remainder
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Set
universe u

-- When the overlap is simply connected, each open piece contributes a free
-- factor. Triviality of the source group forces triviality on either piece.
theorem open_side {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    [ConnectedSpace X] (h : Trivial X) {U V : Set X}
    (hu : IsOpen U) (hv : IsOpen V) (cover : U ∪ V = univ)
    (inter : IsSimplyConnected (U ∩ V)) : IsSimplyConnected U := by
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  have meet := inter.isPathConnected.isConnected
  let : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp
    (hu.isConnected_iff_isPathConnected.mp (Neck.connected_piece hu hv cover meet))
  let : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp
    (hv.isConnected_iff_isPathConnected.mp
      (Neck.connected_piece hv hu (by rwa [union_comm]) (by rwa [inter_comm])))
  obtain ⟨x, xu, xv⟩ := meet.nonempty
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, ?_⟩
  intro y γ
  obtain ⟨e⟩ := Neck.split hu hv cover inter x y ⟨x, xv⟩
  let i := e.symm.toMonoidHom.comp Monoid.Coprod.inl
  have inj : Function.Injective i := e.symm.injective.comp Monoid.Coprod.inl_injective
  have sub : Subsingleton (FundamentalGroup U y) := ⟨fun a b => inj ((h x).elim _ _)⟩
  rw [← Path.Homotopic.Quotient.eq]
  exact congrArg FundamentalGroup.toPath
    (sub.elim (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl y))))

-- Lift a relative open cover to the subtype C and move the result back.
theorem relative_side {X : Type*} [TopologicalSpace X] (C A B : Set X)
    [LocallyPathConnectedSpace C] [ConnectedSpace C] (h : Trivial C)
    (ha : IsClosed A) (hb : IsClosed B) (disj : Disjoint A B)
    (overlap : IsSimplyConnected (C \ (A ∪ B))) : IsSimplyConnected (C \ A) := by
  let U : Set C := Subtype.val ⁻¹' Aᶜ
  let V : Set C := Subtype.val ⁻¹' Bᶜ
  have cover : U ∪ V = univ := by
    apply Set.eq_univ_of_forall
    intro p
    by_cases e : p.val ∈ A
    · exact Or.inr (fun b => Set.disjoint_left.mp disj e b)
    · exact Or.inl e
  have emb := Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ C)
  have meet : IsSimplyConnected (U ∩ V) := by
    rw [← emb.isSimplyConnected_image]
    convert overlap using 1
    ext x
    simp [U, V, and_assoc]
    exact fun h _ _ => h
  have side := emb.isSimplyConnected_image.mpr
    (open_side h (ha.isOpen_compl.preimage continuous_subtype_val)
      (hb.isOpen_compl.preimage continuous_subtype_val) cover meet)
  convert side using 1
  ext x
  simp

theorem interior_band {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
    (a : E.tubes.Index) : IsSimplyConnected (E.tubes.removedBand a) := by
  apply (E.tubes.smooth a).isEmbedding.isSimplyConnected_image.mpr
  let I := Ioo (-1 : ℝ) 1
  let : ContractibleSpace I := (convex_Ioo _ _).contractibleSpace ⟨0, by constructor <;> norm_num⟩
  let i : I → Icc (-2 : ℝ) 2 := fun t => ⟨t.val, by
    have lo : -1 < t.val := t.property.1
    have hi : t.val < 1 := t.property.2
    constructor <;> linarith⟩
  have hi : Topology.IsEmbedding i :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp Topology.IsEmbedding.subtypeVal
  let j : Neck.S2 × I → Tube := Prod.map id i
  have hj : Topology.IsEmbedding j := Topology.IsEmbedding.id.prodMap hi
  have eq : {z : Tube | (-1 : ℝ) < z.2.1 ∧ z.2.1 < 1} = range j := by
    ext z
    constructor
    · intro h
      exact ⟨(z.1, ⟨z.2.val, h⟩), rfl⟩
    · rintro ⟨x, rfl⟩
      exact x.2.property
  rw [eq]
  exact hj.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace (hY := Neck.band)

end Poincare.Remainder
