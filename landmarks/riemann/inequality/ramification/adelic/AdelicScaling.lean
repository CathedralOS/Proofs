import FiniteGroup
import ChosenLevel
import ScalarLevel

noncomputable section
namespace Inequality.Ramification.FiniteGroup
open New Quadratic.Level Quadratic.Level.Finite
attribute [local instance] Quadratic.Level.residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ}
    {D : @Data P (Quadratic.fields cutoff)} {H : Type} [Group H] (G : FiniteGroup D H)

def scalarMatrix (D : @Data P (Quadratic.fields cutoff)) : fractions D →* Mat D (A D) :=
  (Matrix.scalar (Fin (width D))).toMonoidHom.comp ((Units.coeHom _).comp (localScalar D))

/-- Only containment in the ambient group remains to be checked.
    No scalar action or small-level criterion is supplied. -/
def Contains : Prop := ∀ z, ∃ h, G.ambient h = scalarMatrix D z

variable (inside : G.Contains) (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

def insert (inside : G.Contains) : fractions D →* H where
  toFun z := (inside z).choose
  map_one' := G.faithful ((inside 1).choose_spec.trans
    ((map_one _).trans (map_one G.ambient).symm))
  map_mul' a b := by
    apply G.faithful
    rw [map_mul G.ambient, (inside a).choose_spec, (inside b).choose_spec, (inside (a * b)).choose_spec, map_mul]

theorem image (z : fractions D) : G.ambient (G.insert inside z) = scalarMatrix D z :=
  (inside z).choose_spec

theorem central (z : fractions D) (h : H) : Commute h (G.insert inside z) := by
  apply G.faithful
  rw [map_mul, map_mul, G.image]
  exact (Matrix.scalar_commute (localScalar D z).val (fun _ => mul_comm _ _) (G.ambient h)).symm

include hl in
theorem mem_chosen (z : fractions D) : G.insert inside z ∈ G.chosen := by
  let _ : Nonempty (Fin (width D)) := ⟨⟨0, width_pos D hl⟩⟩
  have all (w : fractions D) : Congruence.Holds (scale D) (G.ambient (G.insert inside w)) := by
    rw [G.image]
    exact (Congruence.scalar_iff (d := Fin (width D)) (scale D) _).mpr (scalar_chosen D hl w)
  exact ⟨all z, by rw [← map_inv]; exact all z⁻¹⟩

include hl in
theorem mem_level (z : fractions D) :
    G.insert inside z ∈ G.level ↔ Quadratic.Level.reduce D z = 1 := by
  let _ : Nonempty (Fin (width D)) := ⟨⟨0, width_pos D hl⟩⟩
  have all (w : fractions D) :
      Congruence.Holds (n D) (G.ambient (G.insert inside w)) ↔ Quadratic.Level.reduce D w = 1 := by
    rw [G.image]
    exact (Congruence.scalar_iff (d := Fin (width D)) (n D) _).trans (scalar_kernel D w)
  constructor
  · intro h
    exact (all z).mp h.2.1
  · intro h
    refine ⟨G.mem_chosen inside hl z, (all z).mpr h, ?_⟩
    rw [← map_inv]
    exact (all z⁻¹).mpr (by rw [map_inv, h, inv_one])

def scaling (inside : G.Contains) (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D) :
    Scaling G.principalData where
  scalar := G.insert inside
  inside := G.mem_chosen inside hl
  commute z k := G.central inside z k.val
  congruent z a b eq hb := (reduce_kernel D z a b eq hb).symm.trans (G.mem_level inside hl z).symm

end Inequality.Ramification.FiniteGroup
end
