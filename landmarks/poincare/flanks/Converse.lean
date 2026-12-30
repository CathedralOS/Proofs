import Match
import Port

namespace Poincare.Flanks
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Set
open ConnectedSumQuotient
open scoped Manifold ContDiff
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool)

-- Every point of the punctured summand that projects to the old
-- core is on its fixed base, including points on the port.
theorem on_core {y : State E} [ChartedSpace Model (stage E y)]
    {A : Set (Ambient E)} {c : BallChart 3 (𝓡 3) (stage E y)}
    (m : Marked E a s y A c) (q : c.interior) (b : E.tubes.core)
    (same : dst E (E.capping.coreInclusion b) = q.val.val) : q.val.val ∈ A := by
  have mem := (Set.ext_iff.mp m.punctured q.val.val).mp ⟨c.interiorToPunctured q, rfl⟩
  rcases mem with base | ⟨z, hz⟩
  · exact base
  have cap : E.capping.cap (a, s) (ray z) = E.capping.coreInclusion b :=
    (dst_emb E).injective (hz.trans same.symm)
  obtain ⟨v, hv⟩ := (Set.ext_iff.mp (E.capping.core_cap_intersection (a, s)) _).mp
    ⟨mem_range_self b, ray z, cap⟩
  have hit : port E a s v = q.val.val := (congrArg (dst E) hv).trans same
  exact ((Set.ext_iff.mp m.seam _).mpr ⟨v, hit⟩).2

-- Carry the local inverse back to the original manifolds. This avoids
-- assuming that our choice of a surgery atlas is canonical.
theorem recover_chart {x y : State E} [ChartedSpace Model (stage E x)]
    [ChartedSpace Model (stage E y)] [IsManifold (𝓡 3) ∞ (stage E y)]
    {A : Set (Ambient E)} {c : BallChart 3 (𝓡 3) (stage E y)}
    (m : Marked E a s y A c) (f : Cylinder.Piece E a s A c)
    (g : c.interior → stage E x)
    (formula : ∀ q, (g q).val = f.map (c.interiorToPunctured q))
    (p : c.interior) (regular : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g p)
    (l : PartialDiffeomorph (𝓡 3) (𝓡 3) (stage E y) E.capped.Carrier ∞)
    (r : PartialDiffeomorph (𝓡 3) (𝓡 3) (stage E x) M.Carrier ∞)
    (hl : p.val ∈ l.source) (hr : g p ∈ r.source)
    (fl : Fits E y (dst E) l.toOpenPartialHomeomorph)
    (fr : Fits E x (src E) r.toOpenPartialHomeomorph) :
    ∃ k : PartialDiffeomorph (𝓡 3) (𝓡 3) E.capped.Carrier M.Carrier ∞,
      l p.val ∈ k.source ∧
      (∀ q, E.capping.coreInclusion q ∈ k.source → k (E.capping.coreInclusion q) = q.val) ∧
      (∀ z, E.capping.cap (a, s) (ray z) ∈ k.source →
        k (E.capping.cap (a, s) (ray z)) = band E a (half E a s z)) := by
  obtain ⟨i, hi, ei⟩ := inclusion c.interior p
  obtain ⟨j, hj, ej⟩ := regular
  let u := i.trans l
  let v := j.trans r
  have hu : p ∈ u.source := ⟨hi, show i p ∈ l.source from (ei hi) ▸ hl⟩
  have hv : p ∈ v.source := ⟨hj, show j p ∈ r.source from (ej hj) ▸ hr⟩
  let k := u.symm.trans v
  have fit (b) (h : b ∈ k.source) :
      dst E b = (u.symm b).val.val ∧
      src E (k b) = f.map (c.interiorToPunctured (u.symm b)) := by
    let q := u.symm b
    have a1 : q ∈ u.source := u.toPartialEquiv.map_target h.1
    have a2 : q ∈ v.source := h.2
    constructor
    · have e : i q = q.val := (ei a1.1).symm
      exact (congrArg (dst E) (u.toPartialEquiv.right_inv h.1).symm).trans
        ((fl _ a1.2).trans (congrArg Subtype.val e))
    have e : j q = g q := (ej a2.1).symm
    exact (fr _ a2.2).trans ((congrArg Subtype.val e).trans (formula q))
  refine ⟨k, ?_, ?_, ?_⟩
  · have e : l p.val = u p := congrArg l (ei hi)
    rw [e]
    exact ⟨u.toPartialEquiv.map_source hu,
      show u.symm (u p) ∈ v.source from (u.toPartialEquiv.left_inv hu).symm ▸ hv⟩
  · intro b h
    obtain ⟨q, kq⟩ := fit _ h
    exact (src_emb E).injective (kq.trans ((f.fixed _ (on_core E a s m _ b q)).trans
      (q.symm.trans (common E b).symm)))
  intro z h
  obtain ⟨q, kq⟩ := fit _ h
  exact (src_emb E).injective (kq.trans (f.radial _ z q.symm))

end Poincare.Flanks
