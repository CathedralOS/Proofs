import AlexanderCone
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real

namespace Poincare.Cone
open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Surface E ≃ₜ Surface F)

/-- Right derivatives of the rays determine any derivative at the cone point. -/
theorem derivative_on_sphere {L : E →L[ℝ] F} (h : HasFDerivAt (extend f) L 0)
    (z : Surface E) : L (z : E) = (f z : F) := by
  have along : HasDerivAt (extend f ∘ fun t : ℝ => t • (z : E)) (L (z : E)) 0 := by
    simpa using h.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).smul_const (z : E)) (by simp)
  have image : HasDerivAt (fun t : ℝ => t • (f z : F)) (f z : F) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (f z : F)
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ along.hasDerivWithinAt
    (image.hasDerivWithinAt.congr_of_mem (fun t ht => ray f z t ht) self_mem_Ici)

theorem agrees {L : E →L[ℝ] F} (h : ∀ z : Surface E, L (z : E) = (f z : F)) (x : E) :
    L x = extend f x := by
  by_cases hx : x ≠ 0
  · calc L x = L (‖x‖ • (direction x hx : E)) := congrArg L (radial x hx).symm
         _ = extend f x := by rw [map_smul, h, off f x hx]
  simp [not_ne_iff.mp hx]

theorem differentiable_iff :
    DifferentiableAt ℝ (extend f) 0 ↔
      ∃ L : E →L[ℝ] F, ∀ z : Surface E, L (z : E) = (f z : F) := by
  constructor
  · exact fun h => ⟨_, derivative_on_sphere f h.hasFDerivAt⟩
  rintro ⟨L, h⟩
  rw [← show (⇑L) = extend f from funext (agrees f h)]
  exact L.differentiableAt

/-- Any changed chord on the unit sphere rules out differentiability at the tip. -/
theorem changed_chord {a b : Surface E} (changed : dist (f a) (f b) ≠ dist a b) :
    ¬ DifferentiableAt ℝ (extend f) 0 := by
  intro h
  obtain ⟨L, eq⟩ := (differentiable_iff f).mp h
  apply changed
  change dist (f a : F) (f b : F) = dist (a : E) (b : E)
  rw [← eq, ← eq, dist_eq_norm, dist_eq_norm, ← map_sub, agrees f eq, norm_extend]

/-- info: 'Poincare.Cone.changed_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms changed_chord

end Poincare.Cone
