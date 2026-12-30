import Core

namespace Poincare.Germ
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Radial Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (v : Speed)

noncomputable def paste (q : CollarDomain) :=
  if 0 ≤ q.2.val then E.capping.coreInclusion (liftCore E a s v q)
  else E.capping.cap (a, s) (ray (shellPoint q))

theorem contact (q : CollarDomain) (h : 0 = q.2.val) :
    E.capping.coreInclusion (liftCore E a s v q) =
      E.capping.cap (a, s) (ray (shellPoint q)) := by
  have t : q = (q.1, Radial.zero) := Prod.ext rfl (Subtype.ext h.symm)
  have l : liftCore E a s v q =
      E.tubes.coreBoundarySphere (a, s) (E.capping.attaching (a, s) q.1) :=
    Subtype.ext ((on_core E a s v q h.le).trans
      ((congrArg (Radial.original E a s v) t).trans (at_zero E a s v q.1)))
  have r : ray (shellPoint q) = sphereToClosedCell q.1 := by
    apply Subtype.ext
    change (shellPoint q).2.val • q.1.val = q.1.val
    rw [on_cap _ h.ge, ← h, add_zero, one_smul]
  rw [l, r, E.capping.boundary_eq]

theorem continuous_paste : Continuous (paste E a s v) :=
  Continuous.if_le (E.capping.coreInclusion.continuous.comp (continuous_lift E a s v))
    ((E.capping.cap _).continuous.comp (ray.continuous.comp continuous_shell))
    continuous_const (continuous_subtype_val.comp continuous_snd) (contact E a s v)

theorem at_core (q : CollarDomain) (h : 0 ≤ q.2.val) :
    paste E a s v q = E.capping.coreInclusion (liftCore E a s v q) := ite_eq_left h

theorem at_cap (q : CollarDomain) (h : q.2.val ≤ 0) :
    paste E a s v q = E.capping.cap (a, s) (ray (shellPoint q)) := by
  rcases h.eq_or_lt with e | lt
  · exact (at_core E a s v q e.ge).trans (contact E a s v q e.symm)
  exact ite_eq_right (not_le.mpr lt)

theorem sides (q : CollarDomain) :
    (0 ≤ q.2.val → ∃ b : E.tubes.core,
      paste E a s v q = E.capping.coreInclusion b ∧ Radial.original E a s v q = b.val) ∧
    (q.2.val ≤ 0 → ∃ r : Radius, r.val = 1 + q.2.val ∧
      paste E a s v q = E.capping.cap (a, s) (ray (q.1, r))) :=
  ⟨fun h => ⟨_, at_core E a s v q h, (on_core E a s v q h).symm⟩,
    fun h => ⟨_, on_cap q h, at_cap E a s v q h⟩⟩

end Poincare.Germ
