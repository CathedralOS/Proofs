import Line

namespace Poincare.Radial
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable (v : Speed)

noncomputable def slide : Shell ≃ₜ Shell :=
  (Homeomorph.refl Neck.S2).prodCongr (changeRadius v)

theorem fixed (z : Shell) (h : z.2.val ≤ 1 / 2) : slide v z = z :=
  Prod.ext rfl (Subtype.ext (center v _ h))

theorem rim (p : Neck.S2) : slide v (p, Interiors.outer) = (p, Interiors.outer) :=
  Prod.ext rfl (Subtype.ext (high v))

theorem adjusted_level (s : Bool) (z : Shell) (h : 3 / 4 ≤ z.2.val) :
    level s (slide v z).2 =
      if s then 1 + v.val * (z.2.val - 1) else -(1 + v.val * (z.2.val - 1)) := by
  have eq : (slide v z).2.val = adjust v z.2.val := rfl
  cases s <;> simp [level, eq, end_formula _ _ h] <;> ring

theorem polar_inj : Function.Injective polar := by
  intro p q h
  exact Subtype.ext ((recover p).symm.trans ((congrArg (fun z => (ray z).val) h).trans (recover q)))

theorem slides (p : ringDomain) : ∃ q : ringDomain, polar q = slide v (polar p) := by
  apply Flanks.covers
  · intro h
    have e : changeRadius v (polar p).2 = changeRadius v Interiors.inner :=
      h.trans (Subtype.ext (low v).symm)
    exact (bounds p).1.ne' (congrArg Subtype.val ((changeRadius v).injective e))
  intro h
  have e : changeRadius v (polar p).2 = changeRadius v Interiors.outer :=
    h.trans (Subtype.ext (high v).symm)
  exact (bounds p).2.ne (congrArg Subtype.val ((changeRadius v).injective e))

theorem returns (p : ringDomain) : ∃ q : ringDomain, polar q = (slide v).symm (polar p) := by
  apply Flanks.covers
  · intro h
    have e : (polar p).2 = Interiors.inner :=
      ((changeRadius v).apply_symm_apply (polar p).2).symm.trans
        ((congrArg (changeRadius v) h).trans (Subtype.ext (low v)))
    exact (bounds p).1.ne' (congrArg Subtype.val e)
  intro h
  have e : (polar p).2 = Interiors.outer :=
    ((changeRadius v).apply_symm_apply (polar p).2).symm.trans
      ((congrArg (changeRadius v) h).trans (Subtype.ext (high v)))
  exact (bounds p).2.ne (congrArg Subtype.val e)

end Poincare.Radial
