import AdelicScaling
import FractionChecks

namespace Inequality.Ramification.FiniteGroup
open New Quadratic.Level Quadratic.Level.Finite
attribute [local instance] Quadratic.Level.residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ}
    {D : @Data P (Quadratic.fields cutoff)} {H : Type} [Group H]
    (G : FiniteGroup D H) (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

include hl

/-- A lift of a nonidentity residue separates the congruence levels. -/
theorem strict (inside : G.Contains) : G.level < G.chosen := by
  obtain ⟨z, _, _, _, _, _, ne⟩ := bad_denominator D
  exact lt_of_le_not_ge inf_le_left (fun le =>
    ne ((G.mem_level inside hl z).mp (le (G.mem_chosen inside hl z))))

/-- A nontrivial rational point lies outside the auxiliary subgroup. -/
theorem proper (g : H) (hg : g ∈ G.rational) (hne : g ≠ 1) : G.chosen < ⊤ := by
  apply lt_of_le_not_ge le_top
  intro le
  have hc : g ∈ G.chosen := le (Subgroup.mem_top _)
  exact hne (G.principalData.free hl 1 g hg (by rw [inv_one, one_mul, mul_one]; exact hc))

end Inequality.Ramification.FiniteGroup
