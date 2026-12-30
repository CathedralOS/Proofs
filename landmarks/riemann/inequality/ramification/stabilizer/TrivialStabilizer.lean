import PrincipalSize
import TraceTest
import FromLevelClasses

noncomputable section
namespace Inequality.Ramification
open New Quadratic.Level Module Matrix NumberField
attribute [local instance] Quadratic.Level.residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} {D : @Data P (Quadratic.fields cutoff)}
  {H : Type} [Group H]

/-- Principal congruences on a definite group. We only need the
    diagonal of the conjugate modulo the additive lattice J.
    The conjugating matrices need not be rational. -/
structure Principal (D : @Data P (Quadratic.fields cutoff)) (H : Type) [Group H] where
  rational : Subgroup H
  level : Subgroup H
  chosen : Subgroup H
  small : level ≤ chosen
  matrices : rational →* Matrix (Fin (width D)) (Fin (width D)) (E D)
  faithful : Function.Injective matrices
  definite : ∀ γ (σ : E D →+* ℂ), (matrices γ).map σ ∈ unitaryGroup (Fin (width D)) ℂ
  A : Type
  [ring : CommRing A]
  embed : E D →+* A
  J : AddSubgroup A
  integral : ∀ a, embed a ∈ J → ∃ q : 𝓞 (E D), a = principal D * (q : E D)
  congruence : ∀ x : H, ∀ γ : rational, x⁻¹ * γ.val * x ∈ chosen →
    ∃ B C : Matrix (Fin (width D)) (Fin (width D)) A, B * C = 1 ∧
      ∀ i, (C * (matrices γ).map embed * B) i i - 1 ∈ J

attribute [instance] Principal.ring

namespace Principal
variable (p : Principal D H) (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

include hl in
theorem free (x g : H) (hg : g ∈ p.rational) (hc : x⁻¹ * g * x ∈ p.chosen) : g = 1 := by
  let γ : p.rational := ⟨g, hg⟩
  obtain ⟨B, C, inv, diag⟩ := p.congruence x γ hc
  have multiple := p.integral _ (Trace.contract p.embed p.J (p.matrices γ) B C inv diag)
  have identity := Trace.identity_of_multiple _ (p.definite γ) _ (Quadratic.Level.large D hl) multiple
  have eq : γ = 1 := p.faithful (identity.trans (map_one p.matrices).symm)
  exact congrArg Subtype.val eq

def levels (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D) : Levels H :=
  ⟨p.rational, p.level, p.chosen, p.small, p.free hl⟩

end Principal
end Inequality.Ramification
end
