import Change
import Patch

namespace Poincare.Patches
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

variable (x : State E)

def Compatible {P R : Stage.{u}} (e : OpenPartialHomeomorph (stage E x) P.Carrier)
    (k : OpenPartialHomeomorph (stage E x) R.Carrier) : Prop :=
  ContMDiffOn (𝓡 3) (𝓡 3) ∞ (e.symm.trans k) (e.symm.trans k).source

theorem same_side {P : Stage.{u}} {i : C(P.Carrier, Ambient E)} (inj : Function.Injective i)
    {e k : OpenPartialHomeomorph (stage E x) P.Carrier}
    (he : Fits E x i e) (hk : Fits E x i k) : Compatible E x e k := by
  apply contMDiffOn_id.congr
  intro p h
  apply inj
  exact (hk _ h.2).trans ((he _ (e.map_target h.1)).symm.trans (congrArg i (e.right_inv h.1)))

theorem across {e : OpenPartialHomeomorph (stage E x) M.Carrier}
    {k : OpenPartialHomeomorph (stage E x) E.capped.Carrier}
    (he : Fits E x (src E) e) (hk : Fits E x (dst E) k) :
    Compatible E x e k ∧ Compatible E x k e := by
  let a := e.symm.trans k
  let U : TopologicalSpace.Opens M.Carrier := ⟨a.source, a.open_source⟩
  let V : TopologicalSpace.Opens E.capped.Carrier := ⟨a.target, a.open_target⟩
  have eq (p) (hp : p ∈ a.source) : src E p = dst E (a p) := by
    exact (congrArg (src E) (e.right_inv hp.1)).symm.trans
      ((he _ (e.map_target hp.1)).trans (hk _ hp.2).symm)
  have images : src E '' (U : Set _) = dst E '' (V : Set _) := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨a p, a.map_source hp, (eq p hp).symm⟩
    rintro ⟨p, hp, rfl⟩
    exact ⟨a.symm p, a.map_target hp, (eq _ (a.map_target hp)).trans
      (congrArg (dst E) (a.right_inv hp))⟩
  obtain ⟨f, hf⟩ := change E U V images
  have fwd : (fun p : U => a p.val) = Subtype.val ∘ f := funext fun p =>
    (dst_emb E).injective ((eq _ p.property).symm.trans (hf p))
  have back : (fun p : V => a.symm p.val) = Subtype.val ∘ f.symm := by
    funext p
    have h : a (f.symm p).val = p.val :=
      (congrFun fwd (f.symm p)).trans (congrArg Subtype.val (f.apply_symm_apply p))
    exact (congrArg a.symm h).symm.trans (a.left_inv (f.symm p).property)
  constructor
  · intro p hp
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (U := U) (f := a) (x := ⟨p, hp⟩)).mp
    rw [fwd]
    exact ((contMDiff_subtype_val (U := V)).comp f.contMDiff).contMDiffAt
  · intro p hp
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (U := V) (f := a.symm) (x := ⟨p, hp⟩)).mp
    rw [back]
    exact ((contMDiff_subtype_val (U := U)).comp f.symm.contMDiff).contMDiffAt

end Poincare.Patches
