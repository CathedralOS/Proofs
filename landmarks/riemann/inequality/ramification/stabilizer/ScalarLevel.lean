import TrivialStabilizer
import LiftFraction

noncomputable section
namespace Inequality.Ramification
open New Quadratic.Level Residues
attribute [local instance] Quadratic.Level.residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} {D : @Data P (Quadratic.fields cutoff)}
  {H : Type} [Group H]

/-- Insert a scalar only at the places above N. Membership in the
    smaller level is read on any presentation with good denominator. -/
structure Scaling (p : Principal D H) where
  scalar : fractions D →* H
  inside : ∀ z, scalar z ∈ p.chosen
  commute : ∀ z (k : p.level), Commute k.val (scalar z)
  congruent : ∀ z (a b : O D), z.val.val * b.val = a.val → IsUnit (modLevel D b) →
    (a - b ∈ modulus D ↔ scalar z ∈ p.level)

variable {p : Principal D H}

def Scaling.reduction (s : Scaling p) (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D) :
    Reduction (p.levels hl) (fractions D) (UnitsAt (residue D)) where
  scalar := s.scalar
  inside := s.inside
  commute := s.commute
  reduce := toResidues D
  onto := toResidues_surjective D
  kernel z := by
    obtain ⟨a, b, _, hb, eq⟩ := presentation z
    change residueUnits D (Quadratic.Level.reduce D z) = 1 ↔ s.scalar z ∈ p.level
    rw [← map_one (residueUnits D), (residueUnits D).injective.eq_iff,
      reduce_kernel D z a b eq hb, s.congruent z a b eq hb]

end Inequality.Ramification
end
