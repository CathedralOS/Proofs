import Shell

namespace Poincare.Radial
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (v : Speed)

noncomputable def zero : collarInterval := ⟨0, by constructor <;> norm_num [collarInterval]⟩

noncomputable def height (t : collarInterval) : Icc (-2 : ℝ) 2 :=
  ⟨if s then 1 + v.val * t.val else -(1 + v.val * t.val), by
    have b : -(1 / 2 : ℝ) < t.val ∧ t.val < 1 / 2 := t.property
    have j := mul_lt_mul_of_pos_left b.1 v.property.1
    have k := mul_lt_mul_of_pos_left b.2 v.property.1
    cases s <;> simp <;> constructor <;> linarith [v.property.2]⟩

noncomputable def tube (q : CollarDomain) : Tube :=
  (E.capping.attaching (a, s) q.1, height s v q.2)

noncomputable def original (q : CollarDomain) := E.tubes.tube a (tube E a s v q)

-- The proposed two-sided parametrization of the *capped* manifold.
-- Only its germ at each point of the attaching sphere matters.
def Bicollar : Prop :=
  ∀ p : Neck.S2, ∃ C : CollarDomain → E.capped.Carrier,
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C (p, zero) ∧
    ∀ᶠ q in 𝓝 (p, zero),
      (0 ≤ q.2.val → ∃ b : E.tubes.core,
        C q = E.capping.coreInclusion b ∧ original E a s v q = b.val) ∧
      (q.2.val ≤ 0 → ∃ r : Radius, r.val = 1 + q.2.val ∧
        C q = E.capping.cap (a, s) (ray (q.1, r)))

theorem at_zero (p : Neck.S2) :
    original E a s v (p, zero) =
      (E.tubes.coreBoundarySphere (a, s) (E.capping.attaching (a, s) p)).val := by
  apply congrArg (E.tubes.tube a)
  refine Prod.ext rfl (Subtype.ext ?_)
  cases s <;> simp [tube, height, zero, SphericalTubeSystem.boundaryLevel]

theorem from_cap (q : CollarDomain) (r : Radius)
    (large : 3 / 4 ≤ r.val) (h : r.val = 1 + q.2.val) :
    original E a s v q = band E a (half E a s (slide v (q.1, r))) := by
  apply congrArg (E.tubes.tube a)
  refine Prod.ext rfl (Subtype.ext ?_)
  change (height s v q.2).val = level s (slide v (q.1, r)).2
  rw [adjusted_level _ _ _ large]
  simp [height, h]

end Poincare.Radial
