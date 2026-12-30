import Radial

namespace Poincare.Germ
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Radial Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (v : Speed)

theorem core_side (q : CollarDomain) (h : 0 ≤ q.2.val) :
    Radial.original E a s v q ∈ E.tubes.core := by
  intro hit
  obtain ⟨b, y, hy, eq⟩ := by
    simpa only [SphericalTubeSystem.core, mem_compl_iff, mem_iUnion,
      SphericalTubeSystem.removedBand, mem_image] using hit
  have same : b = a := by
    by_contra ne
    exact Set.disjoint_left.mp (E.tubes.disjoint ne)
      (mem_range_self y) ⟨tube E a s v q, eq.symm⟩
  subst b
  have ht : y = tube E a s v q := (E.tubes.smooth a).isEmbedding.injective eq
  rw [ht] at hy
  have bnd := mul_nonneg v.property.1.le h
  cases s <;> simp [tube, Radial.height] at hy <;> linarith

noncomputable def clamp (q : CollarDomain) : CollarDomain :=
  (q.1, ⟨max 0 q.2.val, by
    constructor
    · exact lt_of_lt_of_le (by norm_num : -(1/2 : ℝ) < 0) (le_max_left _ _)
    exact max_lt (by norm_num) q.2.property.2⟩)

theorem continuous_clamp : Continuous clamp :=
  continuous_fst.prodMk ((continuous_const.max
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

noncomputable def liftCore (q : CollarDomain) : E.tubes.core :=
  ⟨_, core_side E a s v (clamp q) (le_max_left _ _)⟩

theorem continuous_lift : Continuous (liftCore E a s v) :=
  (((Radial.regular E a s v).contMDiff.continuous).comp continuous_clamp).subtype_mk _

theorem on_core (q : CollarDomain) (h : 0 ≤ q.2.val) :
    (liftCore E a s v q).val = Radial.original E a s v q :=
  congrArg (Radial.original E a s v) (Prod.ext rfl (Subtype.ext (max_eq_right h)))

noncomputable def shellPoint (q : CollarDomain) : Shell :=
  (q.1, ⟨1 + min 0 q.2.val, by
    constructor
    · have t : -(1 / 2 : ℝ) < q.2.val := q.2.property.1
      have : -(1 / 2 : ℝ) < min 0 q.2.val := lt_min (by norm_num) t
      linarith
    linarith [min_le_left (0 : ℝ) q.2.val]⟩)

theorem continuous_shell : Continuous shellPoint := by
  have h : Continuous (fun q : CollarDomain => 1 + min 0 q.2.val) := by fun_prop
  exact continuous_fst.prodMk (h.subtype_mk _)

theorem on_cap (q : CollarDomain) (h : q.2.val ≤ 0) :
    (shellPoint q).2.val = 1 + q.2.val := congrArg (fun t : ℝ => 1 + t) (min_eq_right h)

end Poincare.Germ
